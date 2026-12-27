import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s31838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819738704125280280) (lf 101166210547750) (lf 57349)) (node (lf 53330676293649) (lf 9371810766343270563868) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 1117021365884239974) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 8191210129628363997196) (lf 1892581) (lf 1892581))) (node (node (lf 352267) (lf 131953476034672) (lf 108863999901766) (lf 352267)) (node (lf 12416508069) (lf 918844287226576968) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852041) (lf 114362497499206) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317723713584) (lf 792714904183635988) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10403094675) (lf 16644735111) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 1144050657008795702) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 6272631650169745866760) (lf 14966972615) (lf 14966972615)) (node (lf 3293455) (lf 7305766419586253045782) (lf 3293455) (lf 3293455))) (node (node (lf 828750302635278472) (lf 1026920780799590424) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 1026943873765343304) (lf 16711622809) (lf 16711622809)) (node (lf 122060489244826) (lf 666609716570521612) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424585) (lf 936833390794637338) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1204363) (lf 1143997877296545816) (lf 891813892698193962) (lf 1204363)) (node (lf 123705863905425) (lf 1144039660147687452) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161600707) (lf 96766418878476) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 6124994653782087483412) (lf 1925227) (lf 1925227))) (node (node (lf 7526974222789667537028) (lf 136351656763446) (lf 8781541996272953114686) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 1035947773143072858) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 6051162634893771505672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130791) (lf 891794095985967124) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525703317) (lf 126459138850827) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170915) (lf 1117015865373229114) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 7010528434717234380808) (lf 132505178579145) (lf 132505178579145)) (node (lf 3178785) (lf 6125039693076896153626) (lf 3178785) (lf 3178785))) (node (node (lf 8043618171440365453450) (lf 8265060162915189489688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532085) (lf 136353670594636) (lf 1532085) (lf 1532085)) (node (lf 140202699612319) (lf 7010456379322219577356) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473755) (lf 882806692772347936) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 98967589584907) (lf 891813893100847152) (lf 9463472261)) (node (lf 12013854883) (lf 1116994973712465964) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 10335485978) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 7010456383720266088468) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 136351925198906) (lf 8191291226307494019142) (lf 1695879)) (node (lf 26941055131661) (lf 7379535399074901999670) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 7674512142180183867400) (lf 1679437) (lf 1679437)) (node (lf 140203773386943) (lf 6493974572352735019030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84022336846697872777953286) (lf 1144046255204073483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 9371846814931498893376) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 999900281473581064) (lf 14698569923) (lf 14698569923)) (node (lf 3309867) (lf 8191102050933888303130) (lf 3309867) (lf 3309867))) (node (node (lf 10805813397) (lf 1035953268822163480) (lf 10805813397) (lf 10805813397)) (node (lf 96111964126363120197550110) (lf 139653279285374) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401054597152) (lf 8191075021639542636556) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457387) (lf 936836689329520672) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122439) (lf 1053936880133685292) (lf 1071953475720118320) (lf 1122439)) (node (lf 15369412773) (lf 1117021361991925804) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 130853293113386) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773485287) (lf 7231862348601457147924) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9731940489) (lf 136352327884864) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 1117004869988352054) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 6493947543058389352456) (lf 5436465223) (lf 5436465223)) (node (lf 3514795) (lf 828755799991205910) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233365) (lf 1026915283241369624) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639157) (lf 1144039662563606592) (lf 12416639157) (lf 12416639157)) (node (lf 6510288921) (lf 7674755336560062316552) (lf 6510288921) (lf 6510288921)) (node (lf 3522875) (lf 909828290133966874) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 1035926880811532316) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 9372026973210245202010) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8634112179769926238370) (lf 8781415867995595816972) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3416479) (lf 7231979450987862016036) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548869) (lf 837753102903230488) (lf 7305793449980110340134) (lf 548869)) (node (lf 87046201075363972919787536) (lf 8633977032190565351452) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953460897) (lf 1144050660498456682) (lf 12953460897) (lf 12953460897)) (node (lf 2040039) (lf 7674737324360576057356) (lf 2040039) (lf 2040039))) (node (node (lf 1400971) (lf 16644472971) (lf 114361558040656) (lf 1400971)) (node (lf 1515687) (lf 1035937877538422856) (lf 1515687) (lf 1515687)) (node (lf 13490512069) (lf 114362765934666) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 891813891221798932) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013723795) (lf 1080983764853276683) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 1026926280639512634) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750412361) (lf 7453223270889304653832) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162391) (lf 7674728322658879438870) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 7084387477402337886232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627486793770) (lf 136354744303688) (lf 172627486793770) (lf 172627486793770)) (node (lf 1826911) (lf 6051207673089068548108) (lf 1826911) (lf 1826911)) (node (lf 3293515) (lf 7453223284083444187168) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 819740903416971292) (lf 7305766430581369323562) (lf 1597587)) (node (lf 8264866511433774596240) (lf 116560313548844) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8338874188302428700867) (lf 122055186694156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 7010438369321756573716) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385055) (lf 864793392096739386) (lf 999903577189843006) (lf 385055)) (node (lf 129204361732267) (lf 126459139489894) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 7305541231908302716936) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781943) (lf 936830092259754004) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 139653278580747) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 1117019163908161594) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 8781415865796572561416) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293473) (lf 7231844337501482516506) (lf 3293473) (lf 3293473))) (node (node (lf 18143888236557) (lf 1008922874964869144) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581229) (lf 1035953272311824460) (lf 1581229) (lf 1581229)) (node (lf 9371954918371161129118) (lf 7674539165976971395084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375457) (lf 101165807894560) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 837764098019508268) (lf 1071957878195994672) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 9371810775139363586092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 114359947362336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826572574799) (lf 8191048004439824875540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842271574581133446) (lf 900825487650652224) (lf 936859779073704010) (lf 7600842271574581133446)) (node (lf 11879686315) (lf 8486340043499488362550) (lf 11879686315) (lf 11879686315)) (node (lf 1495239061920104460) (lf 6051207670890045292552) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203706269886) (lf 7305631311597431685142) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 711652314142883974) (lf 7084252369413516525592) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 135802505339063) (lf 1035944475413495872) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295908548) (lf 7674701293364533772296) (lf 14295908548) (lf 14295908548)) (node (lf 3178801) (lf 7305676349792728727578) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 1144039659879251992) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 1144040763417411686) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709957996704) (lf 6272640659568023879692) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309935) (lf 747687704002871332) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9739988966106397196292) (lf 1144008871808172043) (lf 936853188446388286) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 1035927981933772854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177416278150) (lf 122057602613296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773485231) (lf 7231871355800711905300) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715081) (lf 918844280247222283) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 8855419040162426601526) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 7453178234893030866952) (lf 6375989323) (lf 6375989323)) (node (lf 3227913) (lf 828759098526138390) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 918833290231250968) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 8855491103254022799424) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 999873890375893000) (lf 1794139) (lf 1794139)) (node (lf 3375425) (lf 7305766421785276301338) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 6863008536317934354460) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 9372026976508780085344) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 125909249589412) (lf 792710506137124876) (lf 125909249589412) (lf 125909249589412)) (node (lf 3441023) (lf 882795692824231972) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 116558433288203) (lf 891803991590617126) (lf 1106053)) (node (lf 123705863954585) (lf 1117004868243521564) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 96766150443016) (lf 4765294659) (lf 4765294659)) (node (lf 16711983305) (lf 909804096448970764) (lf 16711983305) (lf 16711983305))) (node (node (lf 42334217805837) (lf 864791193073483830) (lf 130854232637528) (lf 42334217805837)) (node (lf 1515685) (lf 1035940076561678412) (lf 1515685) (lf 1515685)) (node (lf 13490495625) (lf 122059750096976) (lf 13490495625) (lf 13490495625)) (node (lf 2023651) (lf 1071957876316946452) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 1144034161448697946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 1117002671233499194) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 6494001586253917896712) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293463) (lf 8191246163922941165590) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 8265006119719660945432) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325099) (lf 9371981927318366765128) (lf 12819325099) (lf 12819325099)) (node (lf 6376087631) (lf 7010438364923710062604) (lf 6376087631) (lf 6376087631)) (node (lf 3408215) (lf 6494019613846566944800) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 900805696709787676) (lf 7305793452179133595690) (lf 872488965)) (node (lf 8265006124671490523280) (lf 1144013272942362668) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 117111747289283) (lf 87970996813846) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411962027) (lf 7674521155976508391444) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302673) (lf 981886982677020730) (lf 891820484265033796) (lf 1302673)) (node (lf 129205167022243) (lf 139653279023230) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416439491) (lf 5534689829625983565832) (lf 120410416439491) (lf 120410416439491)) (node (lf 2089087) (lf 6272586621870053474326) (lf 2089087) (lf 2089087))) (node (node (lf 7822122132367603810436) (lf 1080992562489983082) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622771) (lf 1144050657277231162) (lf 12416622771) (lf 12416622771)) (node (lf 8265082710607389065360) (lf 7453277314084833198088) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211559) (lf 828752501724708890) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305635340) (lf 1026940572009185304) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1417373) (lf 125358957035610) (lf 1417373) (lf 1417373)) (node (lf 53332690018385) (lf 6272613637970259607564) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490145) (lf 855771896036704288) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 900814492802809900) (lf 882802289893998640) (lf 13221666949)) (node (lf 11611185315) (lf 125358554054700) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 11006574628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110621361578709332299202606) (lf 828750302298767380) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473613) (lf 981890277923356683) (lf 1071978764487606360) (lf 3288473613)) (node (lf 11879686309) (lf 8265006136212335362102) (lf 11879686309) (lf 11879686309)) (node (lf 112713566560397) (lf 7231799291609604079624) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195139) (lf 6272631657866327261206) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 8486204919017992585240) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 1117012567240949824) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295793812) (lf 7305793433487435923464) (lf 14295793812) (lf 14295793812)) (node (lf 3309873) (lf 828759098794573850) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 1144050654995529752) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 136355549708400) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772459235) (lf 747674509863337996) (lf 15772459235) (lf 15772459235)) (node (lf 3441009) (lf 7305703376888051138596) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13490004101) (lf 105565196968000) (lf 891820490707484740) (lf 13490004101)) (node (lf 10847144912193109417990) (lf 136351925567546) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964805) (lf 15973417070) (lf 48933166964805) (lf 48933166964805)) (node (lf 9372026984762366017710) (lf 6494019607249497178132) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14027071633) (lf 125357748445256) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 9371954895824997842998) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 828750301493461000) (lf 7449862223) (lf 7449862223)) (node (lf 3195149) (lf 8191147084731138834454) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 125356406407192) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 8486421118188385828936) (lf 136901614297241) (lf 136901614297241)) (node (lf 1558297154224209946) (lf 6124985642184786214924) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506497) (lf 882790195266093082) (lf 3506497) (lf 3506497))) (node (node (lf 14966841503) (lf 9371765730346996776988) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 136354878750822) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911075) (lf 909828289194442764) (lf 16040911075) (lf 16040911075)) (node (lf 83571943604235) (lf 999889283538681892) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1597573) (lf 1035911486239457304) (lf 828759099868315690) (lf 1597573)) (node (lf 123705863938201) (lf 8486511165991677591580) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624713411) (lf 81373255860236) (lf 13624713411) (lf 13624713411)) (node (lf 2040049) (lf 1071933684510818316) (lf 2040049) (lf 2040049))) (node (node (lf 112710479126669) (lf 981884783653765174) (lf 8781532989073698357310) (lf 112710479126669)) (node (lf 1515657) (lf 15302557876) (lf 1515657) (lf 1515657)) (node (lf 50033081294923) (lf 5460866824533992112136) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859763) (lf 882786896731209748) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190675) (lf 1080987063388209163) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174817457) (lf 136353670447162) (lf 16174817457) (lf 16174817457)) (node (lf 132505178595533) (lf 7674593206973476683784) (lf 132505178595533) (lf 132505178595533)) (node (lf 3277083) (lf 999881586957287446) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 954873082366459928) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 1117024662405906504) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 6125012663782550487052) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277145) (lf 7453277327278972731424) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483134469) (lf 136349911932956) (lf 936842186887659562) (lf 2483134469)) (node (lf 2886000675) (lf 8855256905078282829868) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 114359276273686) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857656139946) (lf 6125012668180596998164) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1433739) (lf 1053944576715079738) (lf 999906875724726340) (lf 1433739)) (node (lf 8633913990596238000266) (lf 136355146793066) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634004080183119200394) (lf 828743704423596040) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 210015244501054) (lf 7453178242589612261398) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 7822230220957885309060) (lf 1144042957541720170) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 1026930679088742464) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609772716176) (lf 891813890416492552) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3326247) (lf 7010510430214329516058) (lf 3326247) (lf 3326247))) (node (node (lf 10805813403) (lf 8486511163792654336024) (lf 10805813403) (lf 10805813403)) (node (lf 69823350956091) (lf 126459139752038) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457315920) (lf 7231844329804901122060) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424615) (lf 882793493800976416) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 1008900883591462956) (lf 8191246178216592326704) (lf 73735)) (node (lf 125906229436579) (lf 1035953270164340780) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302198343) (lf 108863060230186) (lf 5302198343) (lf 5302198343)) (node (lf 132507192090799) (lf 7453205263087864905748) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957257) (lf 1053947875249963072) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 1116998272918487094) (lf 1433647) (lf 1433647)) (node (lf 112713499443340) (lf 8191029983444245594120) (lf 112713499443340) (lf 112713499443340)) (node (lf 3293443) (lf 738672808166719510) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768329) (lf 6715389545532692463640) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925142) (lf 9371954901322555981888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6375923735) (lf 7674737322161552801800) (lf 6375923735) (lf 6375923735)) (node (lf 3359035) (lf 8191147086930162090010) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 1116987276057215004) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866543) (lf 1035953273251348570) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007363) (lf 7305676342096147333132) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 891813892295540772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7379382255801213173892) (lf 14228553863) (lf 999906881764573252) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 1035933479491911744) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964745) (lf 12751405118) (lf 48933166964745) (lf 48933166964745)) (node (lf 9372022478413690945710) (lf 765693306419363860) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1543675923) (lf 136352864723016) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 1144039661892517942) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 7453205256490795139080) (lf 16040730831) (lf 16040730831)) (node (lf 3162383) (lf 936849887629803542) (lf 3162383) (lf 3162383))) (node (node (lf 6789122479188201341064) (lf 1144013271600185368) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614280857) (lf 136353670561864) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245066907) (lf 7010429357724455305228) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162439) (lf 8191246166121964421146) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777241) (lf 9371783744745506291740) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575609) (lf 1144042963514409066) (lf 12953575609) (lf 12953575609)) (node (lf 9076870067985174806694) (lf 7305766414088694906892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 702645113813434392) (lf 792724799788285990) (lf 702645113813434392) (lf 702645113813434392)))))) (node (node (node (node (node (lf 90117) (lf 819738704393715736) (lf 999900283486847014) (lf 90117)) (node (lf 87045020344130017658339344) (lf 7527172387765978988572) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691323553) (lf 1117024664419172454) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712081639) (lf 7305793435686459179020) (lf 16712081639) (lf 16712081639))) (node (node (lf 614411) (lf 131953475846155) (lf 999907981276201030) (lf 614411)) (node (lf 11208532105) (lf 116561655791688) (lf 11208532105) (lf 11208532105)) (node (lf 12101460473106039095364) (lf 13288276038) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1657386792661942320) (lf 8781442893991406600212) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013707411) (lf 16644735115) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 7379562422871689527354) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 6493992579054663139336) (lf 16040714439) (lf 16040714439)) (node (lf 3326223) (lf 855766398478565398) (lf 3326223) (lf 3326223))) (node (node (lf 828750302635262088) (lf 8486322012608304431128) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9150449853405433594008) (lf 1117015866312753224) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122060489179290) (lf 8781316788803793485836) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457353) (lf 8191291202118238208026) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 1143997877564981272) (lf 936849888971980842) (lf 1335435)) (node (lf 123708011454617) (lf 1117024659453116444) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235342531) (lf 12349177868) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 6272568606372032331796) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 136351656796214) (lf 909831584239665214) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 136354073051226) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 6272523563778688778248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 8191246162823429537812) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190661) (lf 131956697071627) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 9371954898024021098554) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 7231889363602151653384) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211553) (lf 6272613645666841002010) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539877081226) (lf 1026932875427676184) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1532077) (lf 1026940575498846284) (lf 1532077) (lf 1532077)) (node (lf 1144037465621479630) (lf 7231817308207136849932) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3490139) (lf 891813892027105312) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 819749699509993516) (lf 909828291610361904) (lf 10000343173)) (node (lf 15235080355) (lf 9371783753541599313964) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 96767761055776) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 7231817312605183361044) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433759) (lf 136351925231674) (lf 999907975236354118) (lf 1433759)) (node (lf 24741897609229) (lf 954865387798216758) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 666607517547266056) (lf 44535388921869) (lf 44535388921869)) (node (lf 140204243271902) (lf 828750302432985110) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 100615582834835) (lf 139654620864638) (lf 100615582834835) (lf 100615582834835)) (node (lf 170428463505430) (lf 8486421113790339317824) (lf 170428463505430) (lf 170428463505430)) (node (lf 14698569875) (lf 1071957875511640072) (lf 14698569875) (lf 14698569875)) (node (lf 3391789) (lf 6494019610548032061466) (lf 3391789) (lf 3391789))) (node (node (lf 10805813389) (lf 1053967667331678232) (lf 10805813389) (lf 10805813389)) (node (lf 96114251527134608588390430) (lf 1053968770869837926) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025113761) (lf 8781370831999322030092) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506539) (lf 999887084515426336) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1237127) (lf 1080958477629521964) (lf 882809992917844030) (lf 1237127)) (node (lf 15369281669) (lf 1117024660526858284) (lf 15369281669) (lf 15369281669)) (node (lf 927851487757353094) (lf 104465416306736) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411994831) (lf 6272640663966070390804) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715085) (lf 1144019867529101376) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 125358554136630) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 828747002958528520) (lf 6376005711) (lf 6376005711)) (node (lf 3383707) (lf 7305676347593705472022) (lf 3383707) (lf 3383707))) (node (node (lf 48929945329673) (lf 8855211858086892765208) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974297) (lf 8634112159970596012096) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973286937) (lf 909801897425715208) (lf 5973286937) (lf 5973286937)) (node (lf 3162431) (lf 101165405241370) (lf 3162431) (lf 3162431))) (node (node (lf 12819112095) (lf 1080962877085319196) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588751548590) (lf 1144050659424714842) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15369789637) (lf 828759097855049740) (lf 15369789637) (lf 15369789637)) (node (lf 3359103) (lf 7305766427282834440228) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 864774700399067160) (lf 882796792335859750) (lf 286739)) (node (lf 87046201075363972785569808) (lf 1117002669220233244) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115288670369) (lf 1144050660901109872) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892553) (lf 891789697939456012) (lf 1892553) (lf 1892553))) (node (node (lf 1663115) (lf 139650057355275) (lf 999913478834339920) (lf 1663115)) (node (lf 1368201) (lf 1080973873812209736) (lf 1368201) (lf 1368201)) (node (lf 14027399367) (lf 13556711498) (lf 14027399367) (lf 14027399367)) (node (lf 132507191877809) (lf 909828289731313684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 136354072682586) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 8486367067296275890234) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 7674584199774221926408) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211543) (lf 882787996242837526) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 1026922979822878744) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627486793754) (lf 8634112164368642523208) (lf 172627486793754) (lf 172627486793754)) (node (lf 6510338139) (lf 6272568601973985820684) (lf 6510338139) (lf 6510338139)) (node (lf 3342667) (lf 738678305724858400) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 837755296490422283) (lf 7453340383171314171946) (lf 1597603)) (node (lf 8265006124671624773784) (lf 125356406571052) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1613893) (lf 96766955749396) (lf 1613893) (lf 1613893)) (node (lf 199018785882154) (lf 7231799298206673846292) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 81605370723245044590002182) (lf 864793387331960843) (lf 1071961172301512766) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 128658162745450) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410282221763) (lf 7453115184498247565320) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144050661371723958) (lf 999880487445659668) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 117110136348821) (lf 136354877988966) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 9371981919621785370682) (lf 12550824099) (lf 12550824099)) (node (lf 123709085524113) (lf 7010555456314998652936) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195173) (lf 7305631313796454940698) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 125358553890840) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581213) (lf 136354744336460) (lf 1581213) (lf 1581213)) (node (lf 1144037465621381278) (lf 693631314334793740) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408225) (lf 999900283084193824) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 864785695515344940) (lf 7305766433879904206896) (lf 11074117765)) (node (lf 1315075282931302404) (lf 1026930677746565164) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7822338331541218279556) (lf 10738139168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574767) (lf 6125039689778361270292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187857) (lf 918839882200645643) (lf 999910174259609674) (lf 1187857)) (node (lf 97318390292621) (lf 1116994974383554614) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920055308) (lf 6493929528659879837704) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1148553160883421374) (lf 720658409657204758) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 819738705199775878) (lf 7379400274593406222360) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841239) (lf 136353670496320) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295908500) (lf 855758701897170952) (lf 14295908500) (lf 14295908500)) (node (lf 3211569) (lf 7453250302382673575962) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 1117019161626460184) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117051) (lf 1080992567657365610) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709957996704) (lf 828753600296828940) (lf 123709957996704) (lf 123709957996704)) (node (lf 3342703) (lf 828755800930730020) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79791760533807327459983364) (lf 1144008872681259052) (lf 104465953390654) (lf 79791760533807327459983364)) (node (lf 30239724199971) (lf 1080963978207559734) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 13289062470) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452495) (lf 7453232284685629177876) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456905) (lf 918844284475113544) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 8486511180285328752694) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 693629115311538184) (lf 7449731147) (lf 7449731147)) (node (lf 3260681) (lf 7010555464011580047382) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462613) (lf 116560313384984) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184567) (lf 1117021363334103104) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 1071931485487562760) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408193) (lf 7453340374375221149722) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 7084369465202851627036) (lf 14966579355) (lf 14966579355)) (node (lf 9371806279240076607646) (lf 1144050659827368032) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892455) (lf 8191147079233580695564) (lf 1892455) (lf 1892455)) (node (lf 3473791) (lf 7674737337554715590692) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 981868290979348504) (lf 8781541983078813581350) (lf 1138821)) (node (lf 123708011454623) (lf 125358553923612) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 104462731952136) (lf 5033730115) (lf 5033730115)) (node (lf 2040037) (lf 936825694213242892) (lf 2040037) (lf 2040037))) (node (node (lf 80999653353768227677749252) (lf 864791188308672523) (lf 7305793463174249873470) (lf 80999653353768227677749252)) (node (lf 1351817) (lf 1080976072835465292) (lf 1351817) (lf 1351817)) (node (lf 14027399305) (lf 130855843250256) (lf 14027399305) (lf 14027399305)) (node (lf 2023635) (lf 855765298966937620) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 125359358738443) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 9371846811632964010042) (lf 16174686381) (lf 16174686381)) (node (lf 53331750363153) (lf 828753600028393480) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162395) (lf 909809594007109654) (lf 3162395) (lf 3162395))) (node (node (lf 120409073885339) (lf 1026926278357811224) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 8855491107652069310536) (lf 12819325083) (lf 12819325083)) (node (lf 8523604059) (lf 7305586270103599759372) (lf 8523604059) (lf 8523604059)) (node (lf 3424599) (lf 765699903489130528) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 981870486713761803) (lf 882798991359115306) (lf 1409359877)) (node (lf 1335331) (lf 6863008545114027376684) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 93468555034646) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411765419) (lf 675621313871790100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 1008908580441292858) (lf 8191246189211708604484) (lf 1433745)) (node (lf 6862972516324592599178) (lf 1080990366486626406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314800843) (lf 5682263782215928414216) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438225983) (lf 828747003898052630) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230220957885309074) (lf 1080992560946429963) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170917) (lf 7527172407557188288576) (lf 12148170917) (lf 12148170917)) (node (lf 8855378520966094717072) (lf 792708307113869320) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3227943) (lf 7305649328194964455450) (lf 3227943) (lf 3227943))) (node (node (lf 1279038238836817932) (lf 1117012564556595224) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864793395117523100) (lf 136354073313370) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 53332690018337) (lf 6493974566855176880140) (lf 53332690018337) (lf 53332690018337)) (node (lf 3514795) (lf 8191210140623480274976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 918828887084204043) (lf 7453376415266868084784) (lf 13221798021)) (node (lf 12148056227) (lf 136353670332460) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167501956) (lf 12349390886) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507192090855) (lf 7010483405318030360596) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957261) (lf 981890281211904064) (lf 5435957261) (lf 5435957261)) (node (lf 11879686285) (lf 1026926280371077174) (lf 11879686285) (lf 11879686285)) (node (lf 114912724033677) (lf 7305586267904576503816) (lf 114912724033677) (lf 114912724033677)) (node (lf 3219847) (lf 6493992586751244533782) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768341) (lf 8855139800492854706200) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 1026943873228472384) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376071239) (lf 7674728314962298044424) (lf 6376071239) (lf 6376071239)) (node (lf 3359031) (lf 7305703371390492999706) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 7084324429206577840156) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 1144046260975550576) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 8191102043237306908684) (lf 15369789635) (lf 15369789635)) (node (lf 3457393) (lf 792723700276658212) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10268844169) (lf 105565196386315) (lf 909834889216999492) (lf 10268844169)) (node (lf 88859811120685952352403462) (lf 900825490670551104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 107764890763326) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 828755799856988180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14027202705) (lf 1035937874518523976) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 1035953270835429430) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 7010483398720960593928) (lf 14027448523) (lf 14027448523)) (node (lf 3244301) (lf 855785094336987158) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349909) (lf 1035926880543096856) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 1117004871196311624) (lf 12953526453) (lf 12953526453)) (node (lf 190221619118106) (lf 6272559594774731063308) (lf 190221619118106) (lf 190221619118106)) (node (lf 3522881) (lf 7453376403172240179226) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 7084387479601361141788) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 1144040764491153510) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577847527) (lf 936849886958714892) (lf 16577847527) (lf 16577847527)) (node (lf 94567060045835) (lf 7453250308979743342630) (lf 94567060045835) (lf 94567060045835))))) (node (node (node (node (lf 1204359) (lf 1080947482513244184) (lf 7305703380186586021930) (lf 1204359)) (node (lf 123705863938193) (lf 1117015863359963164) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 82472767504396) (lf 14161584323) (lf 14161584323)) (node (lf 1974473) (lf 8781650055176219508748) (lf 1974473) (lf 1974473))) (node (node (lf 112711552868493) (lf 1008906381149601846) (lf 7674737351848366751806) (lf 112711552868493)) (node (lf 828759099600830600) (lf 126458065748070) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 50032947060803) (lf 5534653800828964536328) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 8781532965983954173972) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 136354475335776) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686353) (lf 1144030866067931194) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573321) (lf 747672310840082440) (lf 123709085573321) (lf 123709085573321)) (node (lf 3375389) (lf 1071939182068957206) (lf 3375389) (lf 3375389))) (node (node (lf 6862900449933387776138) (lf 8265042148516679974936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 9372026963314640552008) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862863) (lf 6272586616372495335436) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359067) (lf 792721501253402656) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 136349911965724) (lf 999892582073565226) (lf 4630618117)) (node (lf 11208532131) (lf 1116992774689177644) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 93468823470106) (lf 112713432342661) (lf 112713432342661)) (node (lf 130857655943338) (lf 6272586620770541846548) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1695883) (lf 1080966174210916410) (lf 1071964470836396100) (lf 1695883)) (node (lf 8633913991695749628042) (lf 136355549446256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456714) (lf 7010429355525432049672) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140204310388959) (lf 693636811892932630) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 30238650343447) (lf 136355549077616) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148056213) (lf 8486403099391829803072) (lf 12148056213) (lf 12148056213)) (node (lf 14698586323) (lf 909828288926007304) (lf 14698586323) (lf 14698586323)) (node (lf 3162411) (lf 7305658335394219212826) (lf 3162411) (lf 3162411))) (node (node (lf 10537361557) (lf 8855446045267516456984) (lf 10537361557) (lf 10537361557)) (node (lf 69823350956087) (lf 128658163007594) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315872) (lf 7305631306099873546252) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457383) (lf 7674737335355692335136) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 1008900880973791243) (lf 909823887658270768) (lf 188423)) (node (lf 11611185285) (lf 136354744074284) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 111062083518506) (lf 56630151028807) (lf 56630151028807)) (node (lf 140203907735783) (lf 720657310145576980) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288604689) (lf 1080969472745799744) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 8265042165009354391606) (lf 3288719403) (lf 3288719403)) (node (lf 114362968211596) (lf 8781325793804024987656) (lf 114362968211596) (lf 114362968211596)) (node (lf 3318163) (lf 7305658333195195957270) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233367) (lf 7084324427007554584600) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076626847213796245654) (lf 1035953271506518080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 188022797303830) (lf 891787498916200456) (lf 188022797303830) (lf 188022797303830)) (node (lf 3391803) (lf 855785094605422618) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 819754098697355292) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866527) (lf 1053967671760863322) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 936849888569327652) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 14228553739) (lf 1071964475802632260) (lf 1138699)) (node (lf 12282355879) (lf 1080969475765698624) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852101) (lf 122058542137406) (lf 48933703852101) (lf 48933703852101)) (node (lf 1974385) (lf 828759098391920660) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 1144024265575612488) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 1117019163639726134) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 7674566185375712411656) (lf 13893198023) (lf 13893198023)) (node (lf 3211535) (lf 101165136805910) (lf 3211535) (lf 3211535))) (node (node (lf 720660063086346376) (lf 6863008534118911098904) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 8265123239698251857992) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 7231790286609372577804) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211591) (lf 7674755346455666966554) (lf 3211591) (lf 3211591))) (node (node (lf 53328528777233) (lf 1026926278626246684) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575601) (lf 136355549839472) (lf 12953575601) (lf 12953575601)) (node (lf 16175128805) (lf 7453340366678639755276) (lf 16175128805) (lf 16175128805)) (node (lf 702645114081869848) (lf 855785095410728998) (lf 702645114081869848) (lf 702645114081869848)))))) (node (node (node (node (node (lf 155653) (lf 837753102634795032) (lf 7231979452087373643814) (lf 155653)) (node (lf 87046200935750735069642768) (lf 8043681221830785957916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953526449) (lf 1144050660230021222) (lf 12953526449) (lf 12953526449)) (node (lf 1974503) (lf 882782498684698636) (lf 1974503) (lf 1974503))) (node (node (lf 1155211) (lf 16644472967) (lf 1071965575314260038) (lf 1155211)) (node (lf 1368229) (lf 981894682009878600) (lf 1368229) (lf 1368229)) (node (lf 12101460473106039095304) (lf 122059079008326) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 202317723467824) (lf 855785094202769428) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14161191059) (lf 1008926172627337306) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 954868686601584698) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 7231862342004387381256) (lf 16040845519) (lf 16040845519)) (node (lf 3195157) (lf 8191210135125922136086) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 1116992773347000344) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9371954905720602493000) (lf 1531963) (lf 1531963)) (node (lf 120410617757850) (lf 5682272791614206427148) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195211) (lf 999883785980543002) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 98966515712011) (lf 101166478983210) (lf 1597579)) (node (lf 123708011454609) (lf 819754099771097132) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 114358605185036) (lf 14161633475) (lf 14161633475)) (node (lf 199018987479114) (lf 6493929535256949604372) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 7527046286980976582794) (lf 1144014369366392843) (lf 936853182003937342) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 125359359426656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 6493884492663606050824) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114783975) (lf 909808494495481876) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235077) (lf 16644866183) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550856883) (lf 136354744188986) (lf 12550856883) (lf 12550856883)) (node (lf 123709085556881) (lf 7305676339897124077576) (lf 123709085556881) (lf 123709085556881)) (node (lf 3244321) (lf 828750302701420570) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 8855355973274968883224) (lf 1286173) (lf 1286173)) (node (lf 1532061) (lf 1117012568046256204) (lf 1532061) (lf 1532061)) (node (lf 1008928926708908190) (lf 7305604284502109274124) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539291) (lf 909828290536620064) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 837764097751072812) (lf 936849889374634032) (lf 11074084997)) (node (lf 12013887651) (lf 8265006130714777223212) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 104464342564896) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574827) (lf 7305604288900155785236) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695903) (lf 1144016568389681163) (lf 1071965570348023878) (lf 1695903)) (node (lf 26941055082509) (lf 8264979114614571089974) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 5682272789415183171592) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204243271870) (lf 7010483406417541988374) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 100615985504407) (lf 6346382606463792283672) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 1117004870659440704) (lf 105015777091751) (lf 105015777091751)) (node (lf 981901281160872082) (lf 7231979435594699227144) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3440941) (lf 828755800259641370) (lf 3440941) (lf 3440941))) (node (node (lf 10537312397) (lf 1080989265095950360) (lf 10537312397) (lf 10537312397)) (node (lf 106115691405495) (lf 1080990368634110054) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101313232) (lf 7305649320498383061004) (lf 15101313232) (lf 15101313232)) (node (lf 3539307) (lf 1071944679627096096) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1368199) (lf 136350985707564) (lf 891817192172601406) (lf 1368199)) (node (lf 125905692565637) (lf 1144050656337707052) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 114361021104176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411994799) (lf 6494001592850987663380) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 1144019866924613643) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 136353670414390) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 7010456377123196321800) (lf 7449747535) (lf 7449747535)) (node (lf 3178761) (lf 7453250300183650320406) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233353) (lf 1116987275788779544) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297269) (lf 1117019164310814784) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287234073) (lf 936823495189987336) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277119) (lf 999900282681540634) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 136351522717724) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588751548574) (lf 136354744500320) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369789605) (lf 7305703363693911605260) (lf 15369789605) (lf 15369789605)) (node (lf 3383707) (lf 855774095059959844) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 900803497418096664) (lf 7453376409769309945894) (lf 548899)) (node (lf 123705863954589) (lf 1026932875696111644) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194036617376) (lf 81372987424776) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16712081637) (lf 8191246158425383026700) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155085) (lf 837769590141796363) (lf 1071971072872398928) (lf 1155085)) (node (lf 12416589989) (lf 136352865091656) (lf 12416589989) (lf 12416589989)) (node (lf 14027399365) (lf 122059347443786) (lf 14027399365) (lf 14027399365)) (node (lf 16174948529) (lf 936849887495585812) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013756563) (lf 136354072715354) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 1116998273186922554) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 738665111585325064) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227927) (lf 7674737329858134196246) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 1116994972370288664) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 8855473093253559795784) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701915) (lf 6493929530858903093260) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391821) (lf 8191093047033168429088) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 864776894657298443) (lf 7674701312056231444522) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 1035926881885274156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1459208065542299714) (lf 108861583835156) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1630363545428901930) (lf 7305586274501646270484) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 864793392365174842) (lf 7453376426261984362564) (lf 1187979)) (node (lf 129205167038635) (lf 131956697628784) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 7674476113383164837896) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712130745) (lf 1071938082557329428) (lf 16712130745) (lf 16712130745))) (node (node (lf 117110136283269) (lf 136354877718539) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824083) (lf 1117021362931449914) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 7231916385199915925512) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227941) (lf 7453205266386399789082) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 136353670168600) (lf 18143888187405) (lf 18143888187405)) (node (lf 1482925) (lf 1117024662674341964) (lf 1482925) (lf 1482925)) (node (lf 1144036915530023070) (lf 8191048000041778364428) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440993) (lf 7231979448788838760480) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 855780692129726512) (lf 13221601413)) (node (lf 1315075282931302404) (lf 1117002670293975084) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8412634141899923931268) (lf 122056528871456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826438324327) (lf 6272613642368306118676) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1140957193) (lf 918839886428602432) (lf 999913472794493008) (lf 1140957193)) (node (lf 11611234469) (lf 7379562420672666271798) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 828744803935240200) (lf 114912724082885) (lf 114912724082885)) (node (lf 3162371) (lf 8191075027137100775446) (lf 3162371) (lf 3162371))) (node (node (lf 819742003801809030) (lf 8043483061248158040088) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 100617327796375) (lf 1144030866470584384) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112082825364) (lf 8191210127429340741640) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244337) (lf 7674611231267590848538) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 1117021360649748504) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 136355147055210) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101198496) (lf 7010510422517748121612) (lf 15101198496) (lf 15101198496)) (node (lf 3375473) (lf 7305676355290286866468) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740205138888510980100) (lf 100067638165515) (lf 999903583229689918) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 136351657132086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 13960151120) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 747678907909849108) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940553) (lf 981894679258415176) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 8855446061760190873654) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 6051252706886319079432) (lf 6375989319) (lf 6375989319)) (node (lf 3293449) (lf 7305703369191469744150) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929289) (lf 981883685014552600) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 1117024661869035584) (lf 12416639129) (lf 12416639129)) (node (lf 190221820584010) (lf 5534689831825006821388) (lf 190221820584010) (lf 190221820584010)) (node (lf 3440961) (lf 855768597501820954) (lf 3440961) (lf 3440961))) (node (node (lf 12819095703) (lf 7379517370382741323804) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 1053968771943579750) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 855785093665898508) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506559) (lf 891802892078989348) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 1008889888475185176) (lf 936839987864404006) (lf 1204357)) (node (lf 88521223381137) (lf 136353670201372) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033746499) (lf 9127526408) (lf 5033746499) (lf 5033746499)) (node (lf 1876169) (lf 8191291194421656813580) (lf 1876169) (lf 1876169))) (node (node (lf 81000833945388945089052676) (lf 864791193341919286) (lf 7674728344649111994430) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 136353133527116) (lf 1515697) (lf 1515697)) (node (lf 936859236700815496) (lf 14898937944) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023603) (lf 7305793440084505690132) (lf 2023603) (lf 2023603))) (node (node (lf 10182728842672787832836) (lf 1035951068658057312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132503030833297) (lf 1117004870256787514) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858317001) (lf 7231871349203642138632) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195163) (lf 936831191771381782) (lf 3195163) (lf 3195163))) (node (node (lf 120407194820755) (lf 1116998270905221144) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550758555) (lf 1117021363870974024) (lf 12550758555) (lf 12550758555)) (node (lf 123710025195727) (lf 675616915825278988) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473751) (lf 8191120068630932701216) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2483101701) (lf 1008892087498440732) (lf 7674737340853250474026) (lf 2483101701)) (node (lf 2617548835) (lf 7084369473998944649260) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 96767089967126) (lf 125908377182403) (lf 125908377182403)) (node (lf 129207851638955) (lf 8191029990041315360788) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695889) (lf 1035930177937129530) (lf 8781541999571487998020) (lf 1695889)) (node (lf 8633859947400709554314) (lf 136354878357606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314768067) (lf 5903624711100845686792) (lf 129207314768067) (lf 129207314768067)) (node (lf 210015244632158) (lf 7010456384819777716246) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 7822230218758660702340) (lf 136355146457194) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170901) (lf 954873085050814528) (lf 12148170901) (lf 12148170901)) (node (lf 8855446076609906966672) (lf 855785093397463048) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260711) (lf 6272640667264605274138) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 9371927857734559154200) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 125359359688800) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 828750301761896460) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539297) (lf 8781505950983259668512) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7231862348606289805445) (lf 116559776374828) (lf 7674737344151785357360) (lf 7231862348606289805445)) (node (lf 15369281699) (lf 1117012565898772524) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 11140792358) (lf 1630279) (lf 1630279)) (node (lf 140203907735787) (lf 7231844334202947633172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214731785) (lf 1008911876090232843) (lf 2214731785) (lf 2214731785)) (node (lf 11611185293) (lf 8486367065097252634678) (lf 11611185293) (lf 11611185293)) (node (lf 114362968260804) (lf 7674521149379438624776) (lf 114362968260804) (lf 114362968260804)) (node (lf 3227907) (lf 828752501456273430) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 1116978479695626264) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 8486511185782886891584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376071191) (lf 882780299661443080) (lf 6376071191) (lf 6376071191)) (node (lf 3408183) (lf 7453277323980437848090) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 7379472334386467536924) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 8855446081551400173658) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789603) (lf 828755799320117260) (lf 15369789603) (lf 15369789603)) (node (lf 3482023) (lf 855785095276511268) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490069641) (lf 109963242962955) (lf 936856486981271620) (lf 13490069641)) (node (lf 11745419427) (lf 116561118920768) (lf 11745419427) (lf 11745419427)) (node (lf 48933703852103) (lf 111063425695806) (lf 48933703852103) (lf 48933703852103)) (node (lf 9372026984762365821102) (lf 7231889370199221420052) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7674638256168252833928) (lf 1053952273296474184) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 1080989267109216310) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 7231844327605877866504) (lf 14027448519) (lf 14027448519)) (node (lf 3260685) (lf 882806692101259286) (lf 3260685) (lf 3260685))) (node (node (lf 101715094446217) (lf 1080962876816883736) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 1008922878186094664) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224209946) (lf 6493920523659648335884) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 7674737332057157451802) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793629) (lf 7379535384781250838556) (lf 53328528793629) (lf 53328528793629)) (node (lf 1441187619047604256) (lf 1080992568731107434) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16040911047) (lf 101164465717260) (lf 16040911047) (lf 16040911047)) (node (lf 100064618266635) (lf 7010555472807673069606) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 1335431) (lf 136349643497496) (lf 792726998811541546) (lf 1335431)) (node (lf 123708011454621) (lf 9371954881531346681884) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 84671790792716) (lf 15235326147) (lf 15235326147)) (node (lf 2040009) (lf 5682272796012252938260) (lf 2040009) (lf 2040009))) (node (node (lf 112711552835717) (lf 1035927978913873974) (lf 891817185730150462) (lf 112711552835717)) (node (lf 1400875) (lf 16644735156) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 5682227753418909384712) (lf 58829979623499) (lf 58829979623499)) (node (lf 135255098540210) (lf 7453376399873705295892) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117108525670547) (lf 1144037459110920203) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 1117012566838296634) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353743) (lf 6494019600652427411464) (lf 132506252353743) (lf 132506252353743)) (node (lf 3391773) (lf 8781650060673777647638) (lf 3391773) (lf 3391773))) (node (node (lf 8043492070650799079562) (lf 1026930676404387864) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 1144050658216755272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862815) (lf 6493947545257412608012) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391835) (lf 8781442900588476366880) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 1144000076588236828) (lf 855785096081817648) (lf 2483200005)) (node (lf 11476967587) (lf 9371765739143089799212) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 108861986488346) (lf 125908377215173) (lf 125908377215173)) (node (lf 129207784521898) (lf 6493947549655459119124) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1302663) (lf 1080966172666970123) (lf 909835982286176326) (lf 1302663)) (node (lf 1417261) (lf 1144046258828066928) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 7231790284410349322248) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140204310388927) (lf 6051252714582900473878) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3691192343) (lf 136355549110384) (lf 3691192343) (lf 3691192343)) (node (lf 828761849185206420) (lf 8633977051981774651456) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916739) (lf 936849886690279432) (lf 14295916739) (lf 14295916739)) (node (lf 3195179) (lf 7674593216869081333786) (lf 3195179) (lf 3195179))) (node (node (lf 10537361549) (lf 1117015863091527704) (lf 10537361549) (lf 10537361549)) (node (lf 69823216705591) (lf 131956697890928) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457250336) (lf 7453205258689818394636) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359083) (lf 891800693055733792) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 936845485422542896) (lf 319495)) (node (lf 15369347237) (lf 8855473077860397006892) (lf 15369347237) (lf 15369347237)) (node (lf 6912811079) (lf 114360618450986) (lf 6912811079) (lf 6912811079)) (node (lf 140203907735759) (lf 8781370836397368541204) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436088337) (lf 1080969471201902603) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 1026930678417653814) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 5903651732698609958920) (lf 1695823) (lf 1695823)) (node (lf 3449251) (lf 747680007421476886) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 954857689203441688) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651826838) (lf 1080989267780304960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 188022394503190) (lf 8191246156226359771144) (lf 188022394503190) (lf 188022394503190)) (node (lf 3473723) (lf 882806692369694746) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 864790094971142172) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 136354744451162) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442819) (lf 765688908372852748) (lf 15772442819) (lf 15772442819)) (node (lf 3187075) (lf 101166076330020) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106507) (lf 119858847760395) (lf 909835988728627270) (lf 106507)) (node (lf 15503646887) (lf 136352328220736) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 130854635290686) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856716849) (lf 7231916391796985692180) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 136353133191244) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 9371981917422762115126) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 720650713075810312) (lf 14966972619) (lf 14966972619)) (node (lf 3244303) (lf 999900282413105174) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635278484) (lf 7084369463003828371480) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711688377) (lf 1026940575230410824) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 7305577262904345001996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227975) (lf 909811793030365210) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293661) (lf 8486367050803601473564) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575585) (lf 1144046262049292400) (lf 12953575585) (lf 12953575585)) (node (lf 16711999717) (lf 7674701295563557027852) (lf 16711999717) (lf 16711999717)) (node (lf 774702707851493400) (lf 891813892429758502) (lf 774702707851493400) (lf 774702707851493400)))))) (node (node (node (node (node (lf 286725) (lf 837753097467133963) (lf 855775194571587622) (lf 286725)) (node (lf 87046201075363972919820304) (lf 1026930676672823324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953526433) (lf 1117024664687607914) (lf 12953526433) (lf 12953526433)) (node (lf 16711999689) (lf 7453376395475658784780) (lf 16711999689) (lf 16711999689))) (node (node (lf 1269899) (lf 16644472843) (lf 111063023157322) (lf 1269899)) (node (lf 1450151) (lf 125357748813896) (lf 1450151) (lf 1450151)) (node (lf 114912455614661) (lf 130855172161606) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194321) (lf 882806691967041556) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403111059) (lf 1053962168901124186) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 8265006138411358617658) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 7305649318299359805448) (lf 1712209) (lf 1712209)) (node (lf 3227925) (lf 7305793441184017317910) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 9371765728147973521432) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1080989268317175880) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 5903633720499123699724) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244363) (lf 8781650062872800903194) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335443) (lf 98966516621340) (lf 1071957877793341482) (lf 1335443)) (node (lf 7084274890716363292816) (lf 900818893063913516) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15235375299) (lf 9395961868) (lf 15235375299) (lf 15235375299)) (node (lf 199018987479082) (lf 828744804740546580) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 7527046286980775231620) (lf 1144014370239397942) (lf 8191291221909447508030) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 136354475704416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 7231754255613330292744) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114783927) (lf 8781559987581718446100) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136316053) (lf 16644866187) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388643) (lf 1144039662160953402) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579089) (lf 765686709349597192) (lf 132505178579089) (lf 132505178579089)) (node (lf 3277089) (lf 7010483408616565243930) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 1117004867975086104) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581237) (lf 1117015866581188684) (lf 1581237) (lf 1581237)) (node (lf 1144037465621479582) (lf 7453178237092054122508) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3318163) (lf 936849888300892192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 837764092583575563) (lf 101166881636400) (lf 13221568645)) (node (lf 15235113123) (lf 1116998272247398444) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 108862389141536) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574823) (lf 693635712381304852) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695919) (lf 1144016569262653498) (lf 8781650087062056714310) (lf 1695919)) (node (lf 1351106279510458380) (lf 1026922981836144694) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104516) (lf 5903633718300100444168) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140204243140798) (lf 7231844335302459260950) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6715326495144419672198) (lf 810733705034432536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 125358554218560) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 7305766411889671651336) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457325) (lf 7010528444612839030810) (lf 3457325) (lf 3457325))) (node (node (lf 720662262378037388) (lf 136354743910424) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405487) (lf 136354878619750) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101313184) (lf 738667310608580620) (lf 15101313184) (lf 15101313184)) (node (lf 3285391) (lf 7305658340891777351716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 1144008872412823596) (lf 909831590682116158) (lf 1630343)) (node (lf 125906229436549) (lf 125356540854326) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035937878814244998) (lf 11811881008) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773485263) (lf 828753600833699860) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 1144019867797536832) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 1144030865799495734) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 7305604282303086018568) (lf 5302214727) (lf 5302214727)) (node (lf 3211529) (lf 765694405930991638) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929301) (lf 900818891721736216) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526455) (lf 9371981922920320254016) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054346862616) (lf 8191291192222633558024) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3350935) (lf 7231979445490303877146) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 1144013271868620828) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 1117024664016519264) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369543845) (lf 7674638245168773726220) (lf 15369543845) (lf 15369543845)) (node (lf 3408255) (lf 7305793448880598712356) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116558434197528) (lf 7674737338654227218470) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 8486421093999130017820) (lf 106113677910169) (lf 106113677910169)) (node (lf 1597507) (lf 93467615510536) (lf 1597507) (lf 1597507)) (node (lf 1974501) (lf 8781541968785162420236) (lf 1974501) (lf 1974501))) (node (node (lf 42333143965709) (lf 837769595577647158) (lf 122058139484248) (lf 42333143965709)) (node (lf 1450149) (lf 125358017249356) (lf 1450149) (lf 1450149)) (node (lf 114912455598217) (lf 13959364688) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507124760752) (lf 101165002588180) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161240211) (lf 1144034160575987723) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 1026930678686089274) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 6272640657369000624136) (lf 62128917192781) (lf 62128917192781)) (node (lf 3277079) (lf 891795195497594902) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 9371783742546483036184) (lf 120407194837147) (lf 120407194837147)) (node (lf 172627285327898) (lf 1117019164847685704) (lf 172627285327898) (lf 172627285327898)) (node (lf 8523620447) (lf 828744804203675660) (lf 8523620447) (lf 8523620447)) (node (lf 3457357) (lf 747685504979615776) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1089541) (lf 864776899690758172) (lf 8781505956480817807402) (lf 1089541)) (node (lf 8265006124671624741008) (lf 136351522848812) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111478853827) (lf 9932832788) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411962059) (lf 7453160227091591118868) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187975) (lf 900822189384204346) (lf 7674737355146901635140) (lf 1187975)) (node (lf 129204361715875) (lf 16644866228) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314784459) (lf 630578720528236552) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712122552) (lf 5903651740395191353366) (lf 16712122552) (lf 16712122552))) (node (node (lf 6641530511650192507012) (lf 136354878021734) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6863008549520194945170) (lf 1117024661466382394) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609906966728) (lf 7305703361494888349704) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3162407) (lf 720660608680460314) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635348) (lf 8265123213309972791320) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1482909) (lf 1144050658485190732) (lf 1482909) (lf 1482909)) (node (lf 1843297) (lf 8781343810401557757964) (lf 1843297) (lf 1843297)) (node (lf 3473761) (lf 7674701306558673305632) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11074183301) (lf 864785695783780396) (lf 7305793455477668479024) (lf 11074183301)) (node (lf 160531180961796) (lf 1117004869317263404) (lf 160531180961796) (lf 160531180961796)) (node (lf 8412670170696942895236) (lf 108862657576996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 110620845065368920025317422) (lf 6493974571253223391252) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 116561118552128) (lf 1071971067906162768) (lf 2214731789)) (node (lf 11611234445) (lf 954868686333149238) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082829) (lf 7010438362724686807048) (lf 114912724082829) (lf 114912724082829)) (node (lf 3187075) (lf 8781370837496880168982) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 1026906487148216344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 8486484164185122619456) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112082825364) (lf 8781505937789120135176) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260721) (lf 8191120065332397817882) (lf 3260721) (lf 3260721))) (node (node (lf 4228128799) (lf 1117024659184680984) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 1144042962440667242) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 7305658327697637818380) (lf 15504023779) (lf 15504023779)) (node (lf 3408241) (lf 765702102512386084) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10268778629) (lf 102266661453835) (lf 1071961177267748926) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 125356809289786) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1507416) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762366017742) (lf 8781397857995132813332) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11879587985) (lf 1008916276754251848) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 1117015865104793654) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 6493974564656153624584) (lf 7449731143) (lf 7449731143)) (node (lf 3178765) (lf 792716003695263766) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349911) (lf 1008905282778824728) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 1144050657679884352) (lf 16711622839) (lf 16711622839)) (node (lf 190221820583962) (lf 5903624713299868942348) (lf 190221820583962) (lf 190221820583962)) (node (lf 3473729) (lf 7305793443383040573466) (lf 3473729) (lf 3473729))) (node (node (lf 14966579351) (lf 1116992773615435804) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 1080990369707851878) (lf 35738356162593) (lf 35738356162593)) (node (lf 196819964190790) (lf 891813890684928012) (lf 196819964190790) (lf 196819964190790)) (node (lf 3539327) (lf 936838888352776228) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 1008889888743620632) (lf 999890383050309670) (lf 1335429)) (node (lf 106113677893785) (lf 1026943870812553244) (lf 106113677893785) (lf 106113677893785)) (node (lf 13356277955) (lf 122054918258696) (lf 13356277955) (lf 13356277955)) (node (lf 16712081609) (lf 999876089399148556) (lf 16712081609) (lf 16712081609))) (node (node (lf 81000834017446539126980612) (lf 900819990092513334) (lf 882809986475393086) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 123159530864736) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 130856782774366) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 7453367392674450538516) (lf 1859795) (lf 1859795))) (node (node (lf 10182728842672787832836) (lf 1053965465221333003) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953460881) (lf 125358554169402) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573325) (lf 7305658325498614562824) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244315) (lf 8191291199919214952470) (lf 3244315) (lf 3244315))) (node (node (lf 120409073901723) (lf 9371810764144247308312) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 9371999941716876279880) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862875) (lf 8781325796003048243212) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227993) (lf 7305703374689027883040) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1409392645) (lf 1053928084040663068) (lf 891806190613872682) (lf 1409392645)) (node (lf 2885984291) (lf 1026920782141767724) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 111060741341206) (lf 117111747322053) (lf 117111747322053)) (node (lf 130857656139978) (lf 8781325800401094754324) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1302667) (lf 1035930178205564986) (lf 936856480538820676) (lf 1302667)) (node (lf 8633913991695816810634) (lf 1144040761269928038) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8043708269824413548682) (lf 6493920521460625080328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 210015244632126) (lf 7305604289999667413014) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 7822230220957683957892) (lf 1144042956669141003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622741) (lf 8043681241621995257920) (lf 12416622741) (lf 12416622741)) (node (lf 8855446076609906933904) (lf 882806691161735176) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3309863) (lf 6494001596149522546714) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 1026943870544117784) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 136354475966560) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 7010483400919983849484) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408231) (lf 7305793446681575456800) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1105927) (lf 981879282806915083) (lf 891809489148756016) (lf 1105927)) (node (lf 125905692565667) (lf 1117015864433705004) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528771) (lf 104465013653546) (lf 4899528771) (lf 4899528771)) (node (lf 132507192090831) (lf 7305631310497920057364) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473609) (lf 1053947874981527616) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 8855301946572114755638) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114362968260748) (lf 675614716802023432) (lf 114362968260748) (lf 114362968260748)) (node (lf 3260675) (lf 7305649325995941199894) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 9371648634557661675544) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 1117015865775882304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973270551) (lf 8781532959386884407304) (lf 5973270551) (lf 5973270551)) (node (lf 3424567) (lf 792718202718519322) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 8264916049926136627228) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866551) (lf 1117015867520712794) (lf 140200551866551) (lf 140200551866551)) (node (lf 15772475619) (lf 7010528436916257636364) (lf 15772475619) (lf 15772475619)) (node (lf 3539313) (lf 882806693040783396) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13490135177) (lf 112162266251275) (lf 107764488273988) (lf 13490135177)) (node (lf 12282290339) (lf 125357211942976) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453641) (lf 114361960628286) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762097385646) (lf 7305676346494193844244) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1204243) (lf 1080973870792310856) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 136354744156214) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 7305631303900850290696) (lf 14966989007) (lf 14966989007)) (node (lf 3293453) (lf 891813891356016662) (lf 3293453) (lf 3293453))) (node (node (lf 101715631349897) (lf 136351522684952) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 125358554284104) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 828743704692031500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227973) (lf 891797394520850458) (lf 3227973) (lf 3227973))) (node (node (lf 35736342732825) (lf 1116994972638724124) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 136355147186282) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911015) (lf 7231979437793722482700) (lf 16040911015) (lf 16040911015)) (node (lf 123154362793995) (lf 7305703377987562766374) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1597575) (lf 136349643530264) (lf 855785095679164458) (lf 1597575)) (node (lf 106113677861009) (lf 136354743943196) (lf 106113677861009) (lf 106113677861009)) (node (lf 13624729795) (lf 87970325725196) (lf 13624729795) (lf 13624729795)) (node (lf 1117024664420122824) (lf 5903633724897170210836) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 6346382602072256233604) (lf 1053942377691824182) (lf 8191246185913173721150) (lf 6346382602072256233604)) (node (lf 25841543503907) (lf 125358956773466) (lf 25841543503907) (lf 25841543503907)) (node (lf 99739700883462732043010058) (lf 5903588682303826657288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114800375) (lf 7674737328758622568468) (lf 17114800375) (lf 17114800375))) (node (node (lf 117110136283283) (lf 1144037459983581280) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 1026943872825819194) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 828755799051681800) (lf 123709085556937) (lf 123709085556937)) (node (lf 3522845) (lf 6051252716781923729434) (lf 3522845) (lf 3522845))) (node (node (lf 8043618172539944263818) (lf 1117002668951797784) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581243) (lf 125358554316876) (lf 1581243) (lf 1581243)) (node (lf 140202699612367) (lf 828747003226963980) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440987) (lf 855785095008075808) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 98967590330412) (lf 882806693846089776) (lf 4630814725)) (node (lf 11476983971) (lf 7084387488397454164012) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 114359544709146) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071985919098699946) (lf 828747003763834900) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433735) (lf 1080966174479351866) (lf 936857580050448454) (lf 1433735)) (node (lf 26941055131685) (lf 139654621200510) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 7305577260705321746440) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140204310257855) (lf 6272613643467817746454) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3691241495) (lf 1144046255808168048) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 1117002671636152384) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 101164197281800) (lf 14295916691) (lf 14295916691)) (node (lf 3244331) (lf 747682206444732442) (lf 3244331) (lf 3244331))) (node (node (lf 88521223348365) (lf 9371954879332323426328) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823216705567) (lf 16644866260) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738332016672) (lf 720652912099065868) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391851) (lf 8781541979780278698016) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 1053936879865249836) (lf 999895880608448560) (lf 581639)) (node (lf 12148056197) (lf 1117019162968637484) (lf 12148056197) (lf 12148056197)) (node (lf 6912794691) (lf 11409227818) (lf 6912794691) (lf 6912794691)) (node (lf 140203907735727) (lf 828752501322055700) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5436219409) (lf 136352327852096) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 9371846809433940754486) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 6272586614173472079880) (lf 5436465227) (lf 5436465227)) (node (lf 3482023) (lf 6494019608349008805910) (lf 3482023) (lf 3482023))) (node (node (lf 18143619751945) (lf 8264916047727113371672) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 136354744238144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 8781541966586139164680) (lf 6510288969) (lf 6510288969)) (node (lf 3506491) (lf 891813891624452122) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 1008905283047260188) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833759) (lf 1117024663613866074) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442787) (lf 8191120057635816423436) (lf 15772442787) (lf 15772442787)) (node (lf 3219847) (lf 1071957877390688292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 221195) (lf 15302295563) (lf 936857586492899398) (lf 221195)) (node (lf 8486322024707295297670) (lf 1144019870549000256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 130855037943876) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713616) (lf 7453277320681902964756) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10134659219) (lf 131955623518320) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1117024661197946934) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 8781370829800298774536) (lf 16040714443) (lf 16040714443)) (node (lf 3260687) (lf 1071957876451164182) (lf 3260687) (lf 3260687))) (node (node (lf 828746454143238280) (lf 8264961083723387158552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184537) (lf 9371927884122838220872) (lf 136902151184537) (lf 136902151184537)) (node (lf 122060489244874) (lf 7453151215494289850380) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293511) (lf 8191264180520473935898) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293657) (lf 1116998271173656604) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389105) (lf 139654621593726) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023753) (lf 855760900920426508) (lf 15504023753) (lf 15504023753)) (node (lf 98966248185880) (lf 936849888703545382) (lf 98966248185880) (lf 98966248185880)))))))
set_option maxRecDepth 524288 in
private def p31838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f543e047bb8faa1eea3c7c7d50f1d1e0e3ea87828f4f1f943de47678ece1f2a3ccc7a70f911cae3e387988e4f1f1c39346d18fbe1b4236bc7df0e55003e36b800e8dab1b5400746d18da2003a366c6cd001d464e06a805923250f061c381d505ca0f0289fc05d227d455e07e805b22ad475e0e591d6a2470224891511f8112447a88cc089223143ee07890fa896f022c25b40a7810a029a051c085014512e604584b8897b022c25e427f80ca09fa15dc08905750ace04482b2856b022415a42b781120ada875c08921d50ae604482b888cb019c232414780c6051a0a7c063029d01e6030807881430214050409f810a027a052c085014905260318148a1bf021c86f419d810e06720cdc0870335068604381a088cf019c233446980ce11a2886c41f2219435e03290d6a3b305ac8e95193a32601a28ebc07f01f6069c0c451d58bba00b28e9c0ff0297018c0a547478faa1d1a8b9c0d722e547460f0814d80c605328b0c2df01b60fbc182473da2c21cf28c8c1d500ba0d048c851038b86440a8e7c3a9044d4736348863c88d7019c23551cb83ca16b28e4c2c50495471e0f285aaa38b44542d551c38c7a1a4436351c18caa1b228dfc0f10a6546f60ec80048f171d9c3c547138fba1c4a39bc07d01a20b1401c80928db3003c36c8736a37703e40a98140a37300a400a848f089d46de0f080c8a36b050c08850ed811243b2877c04721dd1bfe16280d1227909be02e826e81571bfc05551b381e627ce27b80c88db71b6c04b49e993d20eec4f951b1861a03228d7c30f01911de63bc86e48faf1f5c3ba877307ed46b61b68356a27f0b8c89f477b8ef61e163ef8784a357022417680c88977022c25d4315862a03228d4c0ef045112fe04584bea34f13dc2d651a5868200128cfd19f097d468e0188096a3430a1c347473f8dd21cfa8cfc01f01911c0e38180aa8df31be40555143a28609ba37bc6f70e6d467602c803500d145360ac80d505ba0012388c3ef0611001602c80050f4e1cdc136800b000e4532002c0590dda1c44002519b8d660f0a3b2c7c70ec9454600780ab22a21b428ccc1ed06ad465e0638536a32b018c0f781488eef1f643bb46db8db602aa37dc6fb0155454e1c380ab22a606228c9d1770405464607e814085470e1c151518f8b1615ba8c6c2ef07cd462e04082a2a3130ee41f851878fce1d6e3f0875a8e831d0437bc7a70ded461611185cc8db31e9c36c51838fce1e763f0879ca263122c2994759a2621d62380c701015546061f886e38dc61d628bfc58f0d7145f61de838a8fa7038c3e9517b89f20322367c0e10d9d45e603181ed068e051a39dc7dd0e751cce3ec8732a2ef1c94374c7d90dd145ce02e9172a2eb1f943ac51138086444a8b9c03300d11bc63ef86f0a27744ec183516b8102017411c916b054a1cc48b8c7df0e791dfe02e916a8e5f072c0d480ab012a1b6e37c87dd0ddd1b3e0428041013d002639787370d9e1b6c372877f00111bf637e80aa80130024036516f8156118437e877d8fb21df28b6c1ed00c60d1c0a6516b847209ba8b4c0fd2221001603480050281459e0499165860a458e37891618fbe1d2a8afc08b22bb13cc0645111a22202aa386c7d90e19444637f911102811d4636d87508013002423047d3810a06fc3e947098fba1c22369c05b0da5456e02d803501aa05648acc069227302ac89c86e48e331f1c38c5149a2921cba8abc1d3028145563ee872e8e2b1f7c38a47798fba1de28a9c71522a31f7c37d514f815644e4390419f810e067a369c0fd01561be437d86cf0da61c8438a82050b16062a387c70f0f8e1cd28a6c14100d2452e38491498fba1b928a3c1150e461c163ef8704a28302248a0510b8116442a8a2c7e70f7f1f843df51438e6e02ac36d8700a2830bd415b41a3810e068a89fc23904d9068e08381a2a27b0c1489dc0ab0e9244e63ee86f88fa7012404f46df8dbe1f4a1f2c08703450f8e1f280c307c544de32d86c4848710dc2a442418482090c34e513580e60602899c1f90b751dc60c381ae8ed307c41f380c70b550dae351836b0d5d1b8e37187688dc31ec4370877107e544c6371876907e51d4e3b487e50ea50d0e09e8342a25f0df4357479b8f361f9438d512d8d3e1b12895c7a30f661d7a894c7e50f35449e29685cc8dbb1b743ab8342a24b009c01485e0a247091c17b82b4a243158409e855aa23f0bd4159511d895e13523f1c6b50cfe14e63f187e50f9914be29780b50a71446e00a80290895381670282c520a1446611e82cd0565445e39787dd0e911d8e3ee8762a22b02d4062822888c7019c231511380c203a40b88078a2231f1c387510f81760304016510d80ce13ec231510b89fa12fa884c0e903c205b411351078a0a0322882c1050a89440e27b910183ca169287fc0e903c205b41144231815e02f4116422b846202c411550fd8d3e1aba87dc5c321f313dc29b50f7818608b287ac40921e703bc18e50f18d3e1a9430f45a785e219da133c08b0832099a2d1c5a7018a168a877c06101da123c03c4267899a13cc25b425984ce096401650ed85ee0ada875c23f056543a624e8628a1cf12742b950e58a3614ac06450e38fca1f8a870c3710d5d437e087819ca1bb14f429f802ca1b70c0434250d9876e0e2286bc23f05e609fa86ac58b0ad9434e2868511174d) (ReplayFast.packedGroup 6 0x36c64538085011235cc0d38db0a5f712742b6502b8116021c97d4ff39c3a35b40d48e1e9dcb0a8424e902b1dca0d047f952fd875620ea97dc53b0b094be61b98888a5eb4bd41a08e1d1d5e06b46c252f78be21a727dac1fd1f694bd604280871e4238e40d68d98a5e702240438c3a9c770a841c7862711cf1ef43ae48a7810a02240438d9b1e4606b471d489591ce229c1dc889491cf0edc1de88e6a5e324441de88989ca7022c044921e9c8302140438d799af239026dbce93035637fa6bccd791ca606ac6db47558eb61d52977c6dd0fd139067208f26a5db14dc26b52eb9eda3ec40d48dfea5d3008405b814ea5cf19543474e419c8206b46d04d79834e06a46bc52e5835636fa458c58d11614b8e02680a2a5c30914123869ca5bf1e743d585baa5bb020416d8700a5b74a4c1d880a0a5b316ac05885348ef71dec25152d781e614d2366c05d046a1b32274c08309d21be296ac0d101b6327a969c23504954b460f4839903354b3e0f180c8a59b03bc965c1e501914b262818468a58f08f415942ef9f46410483281e305de100c1f052c581fa074c02d86fb0dfa1b44399845f04e54b0e02280789d5b39e43118eaca307460c2b752c182aa058c77752bf85ba0b8473752bd8986025295dc48108fa3c2a6e4c2db05ba372295cc1d301fa062295bd15b0de54ad604482f501914ace029802ca31708dc161918aa5631764957c6a90d394ab6209841120a51cf616d83050e7a462a152c2db046e0afc1525163a2c60c1a955c1e7020e053a490c4fb12414aa60f4839905ea0f82953c399223d0d9635183650d5d4a963d087bd0c8a1892817c2a10c8a40ba951d0e30d694a8614b8180a53f1ec43f641398202066a099c139002a04ca94ec4370aa14a6e29d8242a53314ec2a4529785ee4462496c0e70a690dfe1bf86ae9243107c2324453925a2482224c4490032114a94ac7430f9d4a4e07380a2925b184c49652918d3217a2947c53b0a9515d62c98574a51b14ec2a7528b87720e32944c6870c6d4a1e130833ca50b01dc0c145298a521732941c31f06794a0622085e8a4ff1914314527d8ba218da93dc4af0afd49e63d585b8a4ef16342b8527585ea0f9a939c1ff0b8149c62ea85d300590c5629d857e86170c2c18a526f8cbe0322106c21b041a0322936c1210a950b1e18082c6a4d71d1c3ae5269855a18e2933c78f0f414996041807d0a1e1322931c07f00fa49860fe81b0a4bf13dc29680c8a4bb13fc339525b810613ac37c5259810a038c0645257809a028292ac4bb097e106426d521b81e2486a929c0d9019a035c6f3477988c21de4036525183ca03c44f9524f8bae18da926cdbd20ae11fc8274dbd88e611e48284cf9a49a33e40668dbca49b03540678caaa497021c2cd85970192006c0ce524983ce041c0cd50df8af2437a923c6890639483e049920f040949161b6814ea48707641a081408e7f035c17182390e7d11462f3854b08a1490608081df036a066a91fc19b033e043c2bf523d818e14ca91dc1ed029147562ef91d4a47315a42d2523789ee16aa91ac1a90e8148ce177831ca4631a9c361522f8846108434e515381020b948a9470f86824644387826ca45b0d0407c913f0e1e0502915c7e508951d9627a846487831d941e052298cba1b0a8a4c235233a4524136522780c607b406452258b8608ba911c16b025d488633386c2a43f195431d51b780c646da90ec03100d1486e2e1822ca43307c41f043c98792032290bc2ef03e246ca883c1f1220d485633b86752427175c31e521181fe053a907c6f10e4548363f2844ea3fb14148fe520b8a0211aa883c2fd220d48262808468a40f174431e52058126045608a87070de5480e8bb8204a403105c8ffc50108c547f636091ee8e830b0c3a051fb89ea47ca8fcc33f07c147de26b844aa3eb13d423151f3882e118a8f8c02b089947be17e8676a3db009c13451eb87d60e7c1f451e9838a027a8f3c1f10b4946ee8dd83e0a3cb18f42e885df04d1478e20b846a854f08e48aa873b04da0a9c19f838507c11cfe16080310e7d47860f6814ca3bf1ba403651dd8a06476e20b8464a3770bf436151a3818e0f828c9c4170912113a8b5c04b01c60b541ae51678d820bf41f4515b8dd201a28a6c1cb034e00cc8c9514b81ce134c051473f854a1cfc0344741807208dc04987410549450e3b983f28fcb107420d869c8fc301a48a591568fbf1ec42dc47dd85ba1f560688039058a1f523edc0f10a611f6607f814886bb070c04f435586aa1a541ae46d383ae1b4a3eac07d22cd1bfe03e86fe8db701f436d47cb80ba450a397c0cf0e5d002602f80088f9307348ad42a381020a8a388c2df0e211f1e0e691ba8f8307348a647b980fa468a3d9c2e322d501b602c806c80d30164034406b80b201aa0c4c07f031109b602e826c812f01f404b42a581020a920c5c07f0315063603f818c88c3017c230409380fa024a250c083094109ce02e827284e30174138414180b6050224fc083093d025603e8094854f020415344a38106128a3cbc7db0f711e4e3ed87928f031f6c3c047578fb61d5a3c6c7e10f191d0e3f087428e3b1f8438e46d58fb21b523bac7d90f2d1cb63ec872c8e0f1f6438346f98fba1be2366c7dd0d991dce3ba87728ec31dd43b0471f8eea1c7a3d8c7b30f611e8e3d987a28f7b)) (q (ReplayFast.packedGroup 6 0x11dc23a80610a12355235fc415093d196e05e801b033a0e941f24509803e004423685090c1e113a289c0bf017a23da284c47708ea142428985110a0e030405f80bd00c6018400e889719ae34fc9a486b10b4a4a3c35f8891264a4bc4675807f03a6194432a865b0d820aec6a58d27070e117445a465180ca018468d80571ad64d341748650912301940308d1b00c6335c4488d4b0d82227614a868e91230ed41a0891f08ba227235fc06500c2346c0318cd70d4e1aec35286bf269a22446a548f787f20fa23bcc779196a32640d48cb28ef31de464f81ab19b91de60d681a71939045608a8094801b232469c4007801a001c3bc48f3997e11bc65e48c988ee11f4838489186822272406c8f711e6431c406889726760df41b78890912f019c0308d6908ee430a448c0bd015e08bc03180610c32225c4648cd719fa04f444848c980ce018c23b8f0f02b23ef244bc8150a22206a406c61d11ee23cc05e80af00c6203499c837d06de08bc4648897027a3b2a47bc8f307024cf2479d0c7269e0e0499d86af0c3a030405f86a10d3e186433b933f1e3a120447b88f30c8e23ea9a7c61d11dd4d0e033806500c211d42408d16a18f431c1c09342a69b019c0308d6b0bda356a9a5c0bd00ce018c78a90bf068217b48529167219d4d0e9a190c7018202f4057806700ca018c030822f0c3a0a5414886090c3214dc4778d651e2a405485f8fef1f8241740ac88c905ba1fc440c845b0f914d2606080bd0b554d1e76c8d0d02b23e2a9a2c06500c6018468d8edd02b23e3a477d3450ac2158c4775345902a157c406534386fa431a99fc06700c601846b48cd90aae3572863d33b267d3c76033806321a2431c2ab8f1c9e2f018c03380c1015e14dc8668f170aae43029a0c6470fc54cfe0318067211e420c2ab8efca677030405e933aa673030405e806326724cf40ae933b1df94cf606080bd211e4cee357869f0b554ce606080bd00c21abc34f85ab1a814cde69f815b19994cd60a98ccca667006c0088131075e04d2998d33102b2057c71353319ca205547614fab82b23eaa997c0bd015e4cb611783ab04514a8e95187a8a6571ae43efc7df0fd94ca61f893278ee61fba448c89b03fe2242464c8ef101a07fc464532580ca018c1eb832506bd20061a08800a647019c03180611dee34e40ac8fa2a643206422e880c913f0304057889ea63f0b743e54009801209ba98ec75307e54c6e34b869b04914c6615d931787460ad298ac23505d209ba989c04101c201e2988c019003e0094015930fa1ba1532986c50308c94c0620c84b6a5fb03ec0d5818a8f331a9c362478985c2034437e45798af20f92250c4a10c9e1e643c452f9874a027a97ac4270d391ece05780ad08320144016416782ce0522139c2e304e51ce6085814e8607020c31182390f9609bc3d9873906061d9c32752f3888e013c2f452f1837604e2950c2250a4a172294bc4ff0c5e109c25c5213a1d21e863de87a0a3cb05ac0a45137a4aa135a71dc1871c7514a600f80110b9a14a4291844ca0471e6c0d84fdb8cb624e635286c2917f152c2a8853d089922de351836f0d5d229e35383d10d8d226629d85c30b024904947488f8ba2481c94b863690d712bc26c486186ea01dc0bf484987760fca41ec04d014d20de0458089242520a641488c310524bd441b8619109222fc45980bb015a187445785370a2202140448df320460b041619045051e3f6a41bd2f5111e4ba405d80b9016e1abc350869f23ca22dc33c83eb118e22e43268eff027a202411192a1081920a697a8829113220dc35791e510c2188405d80b9016e1a8434f885d0cf20fac435864d077a41ba41bd2f5075602e405b8089114e4bc441b82a10d5e1a7c1f5883d077a407a453d2f5017602dc04388a70ad2061c357869f23ca16b47b291370542164c49c51378112021c7a249078116021426b48a7a5ea44dc45382a1120e4bc635791e5811602248e649078116021c8f28906a26f44dc045808723c944de87e92f0914f02e405b8089203e43f41f5489991320eac41492f5017602e405b808910ca20ec89b92ff127a4bcc486902b1b62229c1f589430cea4be449a52f390ca0eac41d818725e64c0449a52f3a5fe022c0428089240e135c31e851f0bae187a89bc08b011223f4048913705424bf289bc0850112375244cc899226e022c04492f325fb24d49038926a5e72194150902b121a4bcc0c392fca26f2264481491f8d4a44da488c2c51ba922661d58898920b022c0438582913320a497a80bb017202dc04388990b4a4c3434f83eb120a3d9483683bd25e2061c41e4905923e24142c78910923f162c2c9891ea61b4bd43575151882a454244fc6870a6d226697a86af017602dc04580870d261a7c2d585869053228c97a8899075620a40c3889f1085226697a808b010e22648f2c5851e631a4c357489f811602140098089010e3d146cf82a10586227c79883a723c94c2e111817ca613367c1618f30a60f147c2e65305a1c61ada453c08b0112481c04280250026229a97cc3bd205d35de7288e3f035235da97ac37d25f1229e26c84d70a3e113a380c8a71c820e1c97a46518ca21e6438053039b0a36641a08da0a5eb021404392f51c814c0615092f2a5ff022c042852309ad36c604580870b2e160a453c089114e36c40d481ab1c99) (ReplayFast.packedGroup 6 0xec4978812f19ce0db438783e11a8d238e031806108e222ee2ab8cd091530eac433c37b025d211626984cd098230b499f85c30942019c0318061052221141cf88a9080a219a454c3ed0752217c03092d5017e019c0318057003a0acc3f988a91176238c6838cc91a1a33b468481cd11b6139c8a748e38072459404b48db82b6073410448bb80ca018416e82db1a1d22a603092d500ce019403180571952327c6558c9b1b920734273913c90bf02fc030801d057a0acc46b8ca1057e328a422c8010522134c033806300c20a5419b8845074622a441f88db058a341c66485571a192116400846d185a4cfc2668337017e0a5400e829109a6148c030801b0022211445d8441026e0ec4159885510be018449f48bb90020cdc05f8295003a0a442368061115222ec49888e2927f235c46d4931866e006c00883b1070204ba45dc8a921e20cdc05f8061003a187c45d83b111c70acc46d88d7107d236e033806300c232bc65485571935235e16082c51a0122ee19b80bf017a006c008801d025e0ecc1b682d707c20aec33086c49153019c031806110cf34bc69985571995211605e92f1018221142a388638b0a16b2422c0c1017e018400f801b00220074227813707620acc90a9207108a22a442fcca51a06212e1618d1c908b02fc05e83e700c2218c422885f10ce212c1dc86451a9d22a605f80bd07ce01844548931117624fc46d82a107723482454c061060222a447188d7054219146944d7f9f4e11dc7d14d7b817a02bc0338173045208bc0d281bf07da1f747054d7580ce01948089343201d33e67f684811fd52006400806700c232fc67c8d739d3e12047504cf980c2019c4008cbf1d46018c71680af002230b42e18ea102f6057423f8e95101e4a3c32d8cf91ae3134c96d4cf980ce391472b81c719f235f2616c4a1122b203448d4801985a11e423984a108da20046b780c1015e019429b889f056a3a4473385ed0c0a24526b7c4791adb11dc754480188da30b4239847908ee3aac75480c1017a019c032806300c2170c74c8e6d1c66396c0bd8159264235b4947854b0b5a1a4c34b869b0bf21b04749835f100135b600f80110c02113a67cc1a90ff1320e6618475198130b60308063110b32c42ab8cc2894301842d784a10abe330c2d7888492030e9c1d5812e910b1284442855f00c234fc67e932f02e633f2397c4ef05d201fc01c872e910b203400d801112024ccc442812f074e30b2442c12b11092406406890100c601840f98181101a04841bd8c2d907207f446f492b88b609ba127c235006a03540ac80690dce1b5c127477f80ca018c7fc905120c23bbc7e984cd09de0ba482d80830f911cfe14a905c8acb09bc19f934a89431cfc23c84a10aca1424236880d018202bc032877f1e2e14dc80a82911fde00d411a829520ba035c16e892b103a01a48a4837b06da1b949a5915504dd24ae032901505ba018c78a80bd015e05440ac8fc1045208bc0d281bf07da1f54709477f8e7e2034302845d12551cfe2af856509422034033873f19063ef239fc06700c63c3c0ac881d06ea2212250c4a100ce30b2250c5650a1211e423684731d520ad606080af0a62130429b868d0cf6227c03282b51cd23a6c73e84ef0e7e128474b84cf073e35ec1d2807d046235b416282911cc112860328e690bda0ba427780c1015e14c426085370cf602fc00e84150942188431193171ce91cfe0328e691d3617b417484ef098219ec05f801d0e7e3a5c20a84a10c42188c15d8e748e7f0194734868d1cfa035c74d82e9098219ec05f801d099e35ec03e8d6f056639d4160877f0dee1ee215ac4c10d1a19ec26684d319f235c47528cf9017e007404184e71ade0acc15a932f02a23a046c08ead0e7e39e26b7c0bd015e015c00d82bd07620ea40cd822d1ada393c6ba8e831c7a00c4174872e9adb018c02b80d705ba44ec183874b0de21ee46b781cd1ad935c605e80af00ca018c02b801b1cca38847358d7101ae4afc27380311ae60af41d883a90db6066c11681d3039a3c826b9c0651cde39ac05f801d056618ec73182c10c46217a67cc0bd015e01940318057074a0e8c1cf822d056a392c7328e211cd635c406a81cd257e020c27380310db61cbc1608e39072a398a15ac06300ae0ad471b8e831cba3a9c6c180d705ba05640e6808309ce00c48ac42b580c6018402b84ef056a33e472c8e2f1cfe35fc0ac81cd00fa00c474542b58bda0ba427780bf00c6015c00e8083082a12843108623056a388c6b98e711c9a00c40668159039a3a2e03486e90f111596284846d018202fc057806700ca00742b28e8d1d12399c29b853108e619ec2608e87099a227c7458e9109ce105417485ed0942188431193191ce515962b2850908da030405f80bd015e019c032801d0abe423c8009081211211cc29b8531113e41dc33d84c12122133427782e90bda421c0e08415243612841cf86210c460aec812456580c63cac2b290759df605647d44f2b901a018c030818110393c76239907499bb0e8c0cd4115835a045265eccbd1e5606ac6dd4cbd835a069c6d24c99834a070c04a8e0a990705cc9974509916a12042848067190523ee307844c91ef12bc31b48b58abe142403080671ab5225e032806700c2345c17482e71abe1b046a345098a222034284893a912308d498f450988de))) (q (q (ReplayFast.packedGroup 6 0x144e168851308f20a54747451380ce0a5474442ef80ce0bbc6b78d7285df019c0308c83197d0b4601d82d1052a1042168c2ff0b1211b406080bf017a02bc033806500c6144c14a868d0a6e171c0f981c1081243d411382c907460b44169815124821f2c77b8ffd1fb240846f78f5f006a08d417180cd0fc21c3c19f82ee8f97018c23c87678ab23bea289c2950a25193e2aa8cd28a27019c03180611a721564666441180ce1044127c24f08f20a9e23b9088849f420409dc48120fd00ee4008c2d0076093c23b847902760a9c14a9088854f11e405f80af00c6018400d8011054e0a540c0868d0a26240418e4513803600441d683b1025d128614a9076827700ec127847908ee2004616813b0ece422209dc801185a00ec127847908e602fc05e806500c60a9c2e3813b1f7241dc785900b1b7a03540ac81cd0f820b748d2833f212e144c1fc83e10d820e4c1c890bb1ee240cc27785ed00fe08e43e5413b900230b401d824f08f20a9c032806302763b2c77d8eef1dba0cdc14882dd1db21284471893f1b291286031847900ca3b7411a80d5017a015c00d801107460ec4978812f1d76054403f81cb233a1b948aa892b0df104ee4008c2d0076093c23c82a70942019409d90471ff23e6c19b829101aa05640e68fd3006a08d48ce86e50dce1bac39d86d70e4e081410483ed0c9e0af4126464f834a01947fc88e3076637a41c281a91eae0e5480e82e3231504ee4008c2d0076093c23c82a70942019406b813b20023e3c9a28291039a3f2401a80690dd61c9c102820907da0fbc803864f07460e4c4718f3f03523742327c0bf017a019497883e11e7e0cfc3f042a78b861d2c847413b8076093c23c89310982133432784d3057a0a9c09d80831c21193e01d824f126230b429184791002238c32787f31032202c6fa82c51fb92066008801d067609a2405c801066e22a4440830110e11fce400806300c2110499981811152184c49d464f88da0304057801f00221fcc29482a785ba11e426084cd027637d46df8e110522139c3e48dc682770b7406b847900c6015c01880970de61ba4399806920ea05641488f8b046a116c09d826c849f2004616803b00ce093c15384810ece41fa153c0670ece4202127c06300ce0a9c7878c2d100200ec65585c31f7a019480890810522093c7f642a7985a200401d8cab0b8611b406080bf00ce018c030847f054e41c40c093230c9e148c40d881d0d5e1a8434f86771032208432390848a5323ec29942a7807611fc61688011956170c405883f10aa14a406b86870a46170c06080bf017a019c0328063003e3edc7839009216a05643e0834105ba211419f90931c06144c1f080310b2e0e4403484b720621b948568623054d2156033806500c614a47db8f0720121f041a083f9212520fe3468067249a14a63078528901700ec23f8c2d100232ac2e1806710163edc41f8295249920fe03380631e0e019480487c1067e0d0484983f9017e02f41f08067066e0e8c1c888e3107e40c41608e02901702bc23680c10a6613046168801007632ac2e18291099a134c68788a91a9e0ec442a85631036202c18087fc90ab048442a88cf060223fa6a7c46d100222a417f83370522006c0088137025e151c22083810c3e353c41f893b92760c0446f4d4f818202fc05e801d07460b5c97882bb0b0a493c33085ac8f73035c03380651f8e373c01a82c5256e1ee2694c29d21b122a619b801b002222a2687c337017a019c032806300360044687839f07560fe420292f1025e412c7fb8eed1f2e37947a9815106820354690c0310fc1343e0338063052a3bb47cb8de51fa2057406a8031233a1b9c37887b9012a0af416181a50352406c1d983951ea532ae033908311771d2c2e3485fa11e0a5482f403b985a200401d84110ecf17343a5c1730036004419b81c1025d104603380611a7234fc23a8d3c8077019c0318061007634e4666803f8aae34fa01dcc2d10024cfc250803f082211b403380610076193c4228ca908e2329a01dc411015e11b40608533126200ea37dc6d70e95193e057885e8077170c03380610d1a0cdc01d8d2d098b11c4697403b80ce018c030803b1176354201dc061011a4b54033806308e200ec6698cf702b60734262920f058a0a4468344c5817a019c030801b002206940d4813719ce437c2a44411815e11b406085330cf6170c05e806700ca018c0308057003e356c66b8d1b19fa07344228caf00fa033c4988d5508221a343438d33269a35ac16e84ef0df61c0c32887850ece1ac432786210b5a12e42b48d63098a127a498c0af08da217e0608533003e004447d4845815e004496d403f985a200499f85c3017e02f4033806500c6018402b801b00221304422829110be356c66b8d1b19fa34346aa81cd007e0a5469982dd01b60cdc22d8caf099e07144718d63025e0af41d483a30106139c1b6913d07c20fbc6a5445b85ba08d4162845a91c702bc00891e888b71b6c04b845b0de61ccc137485f89422004616933f108a0a442e1806700c601844718cd319ee341c6a8815b007e018403382951a5e036c0328d1705ba018c66981cd1a0e08d419b8931195606940e283a51952217c9074cab80c2019c14a8d2f015e004404f8ca9127f0b1441f4931866e019403380611a2e018c66980bf017a006c00883a90746) (ReplayFast.packedGroup 6 0x490a0c6c11500ce00ec002818d0729075e18083f6831b101c14a803300ce11b405f80bd00ca018c02b924d01ae1424787901102aa03e48b982dd0dca1b9c38487130de2490c84e82310b8620048618f7703ae01fc8ab86f9067e16441f08385031908c603380c1015e14c411884c11931142606b803300ce11b406080af00ca058c23f900922e61b9c37885090a6208c426081a5012a070c701450980ce018c78385c30aaa42ca1cac395090211fc8574395a16211f485f4005800a019c62342d58b5e1422151c06700360b7417382e320964b4480d428da2e60b7489c4005854617341518395000a045401d815f01aa00cc05f80bd00ce0194031805700d21b943848713051a403c7868f750f8e069c95c914d23220cfc1c283ed07c2426a146c1150076057c284881b1029001608a803b02be0354033806505aa0a340e680051c12373c2848815052a37943e0833f06f6193c16e91a51bf1193e05f80bd07260f821cac2a3022a00ec0af811300ce018c030907f02f2142440a4005807606b416a828d039a04540af80d5006602f403380650036104c284900f000a066c1ca8393206a426c17191a4800b0194033900f039a057c06a80bf017a00741d283b107560acc81a82e3234a00148fc909a88270734170c0d50c9d0a3601d806700c63bdc7868d930a120a3216ac0bd015e006c00881bd19ba027a146c0bf00ce018c00e81ad106a0e941d882b310b23b8c16082c31dda0a3476b42a3822a00ec23680c1017e02f4057806700ca018c00d82d5039a072c0e781d11dee3b6c75b8f011e22196c1fc839307ce066c2cb81bd0a6214dc26082a285ab11b406080af0e2e14c42608537022a00ec0af806700ca0b5434682a31ffa3fdc14887b885471a3433d815f01aa00cc05f80bd00ce018c02b80690dca1b9c37687090e261bc43a882a31b2637943e3871105ba0c2419f8df907da0f841c9838523ae369216ac0c1015e11b438b85370a62045401d815f01aa00cc008801d09a6133c20980690dca1bac37687270ea2080c17082d5013e0ebc307826885c31a3433d80d50066019c03280570d0e203c410900d20260b8492d482181aa02fc0578011003a0b7418382bd25f20acc410480f80ce414c041880e90430fb40af80d500ce0fbc16e8307189e0b7405f80bd00ce0afc8a491f92051203e033806500c63fdc776904f1fa203e495686cc8e2f045401d815f01aa00cc38b87f3a2b61c9238bc5af022a00ec0af80d5017a019c0328063003608140d281ad0e2e373c65e8d9303360e4c1ca8df9245a376238bc1a5015e004405084d3099e104e05781a50022027c0d3815f01aa00cc05e806700ca018c02b801b059e0b541d1819b1ee63ccc7a48f6f1e763adc209919d01f21c5c37345098b6a1422151c1ad05451c5e04082390da10a8e0678094822b00ec030806700c6334c07c80651a2e34e4089846d017a02bc00f801b00221fcc08a8d591ab6055c2aa847b1aba35442e687171a8e490c3858705101e0a8c673865b03364a3c2bd83a325f247da151c06100ce018c66980f900ca345c921870b0e0a203c8b882e7015e004440c8ca922d6027c1678d07057a349411a82a2903300dc0d58116901f0184033806319a603e40d281c3022e00dc6544717901e101c030806700c6334c07c80bf017a015c4008ce700fe1c5c1f083e7067e165c44b86c11abe206427281c32222034c6544819817a02bc1138371121620e40c388c08e2f0184033806319a603e40578011070a0e8c97c8ca9006e06ac95c81170e0e1c5a400c0bd00362002407c06100ce018c66980bd003607640e98d4719ce20060dc83930335045601d806100ce018c66987f3100233dc0a980f9022611b406080af103214cc260817b101e15442698ca9006e033c08a481980760184033806319a61fcc4008cf702a6044c291880100c2018c236801102f62074407860d117d2006030806700c6334c2e18d5d0aaa356a3f9c06100ce018c66987f31ab51fde34b854e8fe715543e5c55f12291f2667a8cfb08de33da3bfc46f19a91d2e0d2864e8da70d043e0464f82b2480c03444f1858a025a271c3a507c1116e0dc822685df191c2f742d18c8e0ad61dd86b6807700ec031806105a20ad4177845b09c620043e544e380ce0184031864f1ab5116e208806700c6116c27184810aaa3c32271c0671aea162403190bf20ae3c3c27182dd052233e42e28d7b1f7a16d43fb87c888b7018c23c84770ab23c5215ac2d10076162403187f310320ad422d847909e222ec71944f18076156422dc03b05a21fcc40c82b50b12019c031845b117638b222dc7f300760b4440c82b50b12155403388bb1d410ad623680bf017a019c03280631042227c15a8ea120ae3c3c80890c501ae0b740ed84f10e963ef40ac87c1234a0cfc84e83f907c20e8c1c8839311c640dc7bb8e0b010206a436942b588da227c41080c1015e14c423982b50e961dfc22d806500c6156476e445b81ae11cc260806300ae15647658f0b03a20a442698ed91b2a00d422d477f88e63e6c148877e904311b4477855f10370e0448d48198fe6019c01d806310321d9c840481980ce00ec03184791017155477b47f380761fcc400c55300ce018c030864e8fe7019c03180611ab61f2e2ac8cd68a27101c2e342d180c20b4428982951971)) (q (ReplayFast.packedGroup 6 0x11e476e82911db208d414a8eef05ba05448b9801d0dc9015e031806119ae11d42388cd519a2142414a8c9b1996015c033855319b1019e031806119ae044c2e1817b198e0a440b081ad19921fe416283b10ff9015e2a987ca807f1bcc396824c803b455422e826e801f151434e4003801e0014001847708f2007401d80110ab243342e6873f00ca40540aa80f901ae45cc16e86e50e12455414892431fde42948a482350802159200ec03b0006055400280610226018c00e817b0fe211cc23c806500ae116401f900b09423ee46de80d5039a0a3201fc00508b21174007803b00060554030811300c600740bd87f108f2004403280570a1200fc6df8f8f019a0a547cd917305ba1b948aa86f9027e09c201fc0610226018c0bd85af02aa00cc01f865b251e019c40283a110f1019e0e680d5017a006c1c2874b033500fe030811300c605ec0e387f9003f06b40d38daa803b003c2368005000600ec0aa80f90226170c00e800f0b86000c002847308f2156485c401d89c614242ac8005007600cc23c801100ca405c70b90cb10be01f420a91730dca1b341488ff0801f00142ac8005001e000c23c803b02aa11dc008811300c60184406881d02f607cc2df87b50ee607cc05e80af080e237c11683f3074a23041db836d1141003e48d85591019000e0028557000a116401f80610076044c031800302f61fc467e80651a360044002846d001e0cfc1a08d4b003a018401d811300c605ec67e8d6505aa173440a401d839a01940308d1b018202f40578057052a34cc16e80db01561c9c2ac933f003a14dc44f85ab0cf61ac4328401d817e02f405780610b5e082410283ed034a069c1f4924b19d5003e3f881cd00c203e402b826b2222036c0c64003807e0044002803b00c2003c6b2846f09c23554135801d0462000c0ec801f1a95000e07c806100ae0504888870b00fa020c0018705195e358c2688116803f01840e9880119d500760308005001e359400f8011007603e401f84e1003a019468d80bf017a02bc19f83411a960fa435885c522ce019c9258ceb00fe093c0e981db1a65093e14a801083b701846b580df0cfa1942033c011007603e401f8061001e359400284e1003a019a00fc011000a003c135803b01f200fc0308d6509c2007406080bf017a02bc02b822d034a007c1278d4b0462076c19f83e1070a0a8c05587190ab24cfc95c9101032633aa151c13f03b70044002800f00c2359401d80f9007e138400e8231017a02bc116801f045e09ac02b911103b622d41b6889a84d701940308d1b05ba0632118c0610461093e03080bd015e0074116801f00ca346c02b82e706820764888823181be063614a8d32803f01f403f8caf036e33aa00ec06500c2346c02b840b080234cc6a582dd01be0d040ec91110fe20da43fa400f8022101c0308005017a02bc01d801f045a070c657807d006e019468d80f9017e015c00e818d1ad2440c2b481b907620e9467582b303a64bf469387190472115c007418d8ab2001200fc061003d0456349869b06bd00fe01d801100c2054c67e8407000a018401d815102a633f401f8d65017a02bc1138067834a138403280611a3603e405f80bd00ae00740e181b907620e946578ceb056601f401b80d303a6349c171823922a64b148fc8d4a807f0184997801f8b8615646b4401180760184008801f02aa055c69f401f800a018c0308ccd08f23bea008c06100c60044666803f0009004600f80d7019a001423b84730022411481f85091bc5004600f80cd000a11cc23c846d018202bc008868d0a6637d426990768023007c06a80cd000a11dc0578067002237cc6bf82d306b9007e01d803300d2104400f8115000a11e40318efb000a11e403080050076044c031817f265e170c2ac908e822b1b9438486e7007600cc0028479022611b4032806300c2015c0bc87f1031a3ea477d900109c61f1c0e680f9210e139c20a8114831b018401d811300c605e43f886e50e121b9c00284770066019402b8fa71df23ffc3e381cd01f2115c22c81158da209ac37c401f800a11cc23c9076800b045401d806300ce007c77b800500c2044c127908102fe4cbc2e180978aaa420a00fc115007611b406080af00ce018c00f8011052a063411892c120ae120482a852900ce14246f280cd0066130404b86e700d1025e066806700c63bb40328ff70066006c3788095012e0a440d281ab1fa23d4c16182a3203645249688341209508c60c68005007604540198067015e00441838155046214246ba91730dce1b5c1488cf9046a093415e835c822f02bc00880a1034a045a271c01f00221334133928f089508c61838155006611b403382311aea45cc37386d7052233e42718e090902382a271c235239108c606080af003e004429484cd098203e40aa80d70066019c05f80bd00d21b9437387090de20a443dc82dd248608c46fc8dc50b2210048a4921b067e138a118c067003a025404b81ab09e20af416082311e664a9c7e6459180ce015c7068e0703b613a2183c0d70066019c23680631e1e12040b18f0d00d21b9c37686f10ea214246c983070982025c16282911dad0c1e031806700ca3b6c16e80c1015e007c0088533089a19ec2f38307058a3b5a284c0af002235c21cac2c5072a1bcc39692d2872b0b14049423180ce018c76b8fe301f2) (q (ReplayFast.packedGroup 6 0x26d2582c6ab0d392b3e58283bd159d2b2e1dd83b9159509ce13981ef06a9040e08181050d393d2605a80c5045d3cfe19483569e77078c1f34a9386e20d5a545c3b90e21132628684c887932a4c2858a8a878f0f1c1e44f338a8212e2784c6450fc5129626b9255094a442a783c9ad0ac62de2668cf0919a211dc7834f2f8d261522795c31d05353c86176829a9e2f02cc05883e89e2301e414d4f0b882e119a74bc4ff1d2d1cfe321873e9c0b38147f44ee3860235ca35bd3270d6d3b761dd88ef05693b6e2c991830d693b5e05a85ac8f43149428b80c88bb31e8487341418bb20502655ccab00593ab6218854e9d4f094c12f802c9d4b1d0c3b54ea3827a1e7e3cf856e898f499c26347cda60a1f3274fc59323061ae274dc30126513a663768e8b0b493a5e045919e9d2b162c0ff8e918ac24b7c86a45bb8c8a4a8c2dd47d78fae1a12737c30121b639bc1f84e8ba25a14143764e83827a162c8c7879f8f3e156a740c4fd0b4939fe27f892b097d39f63d08624975318245d44e75a45e11aa738c55f0ac226626f7cdef0b0939be36f876e9cdb03142984e6b8216052a734c6a50d89399e3cf90d49ccb163c40a4e638b164482730c6470d01397605a85aa9cb313f425c4e4d86f6060a1fbc1ff07ed392e00b802b089538f62e792ae9c73021404580ad01764bb2717ce2f176d004600889ac9c6f3bec8008d3f208e3a3c83582e70682055406b91bc9c5f157c5bc4e2382920d52710c5d504aa17a2708c50f0a222a02704c4fd09fe24fa703c6430c4d37be27e85aa9ba3157c2b089669adf12746b745b79ba2429c2db8fb29ba316cc2d88fae9b9f3ec485285b521510cb6195832d005937262ea8248917722ec26c4dbd89b2039c29b4db786020fc26c1c0c70b49360620c84b890bf162c42f90d49aff016c8b44d7b8ec61c826bac58f268135ce99486b69ae3164c35a4d6f8b264a942b64d6386021a020c6c6a50319353e2c791329a1f106425e479f8f261e7a67cc1fd0b7533d6090855099bb0c3c14d4c478c32311a66cc695245132ae35485db0d39326e02480e5013d326629d8549251e320e20c8c4f80a21132623c60f155d246e326891b228a1ada616c91b228a2f2e32686b4921709f44854bc981c6027a1edc58f0d69065e0cb83db0b022f1634986c69787193439f4b938d520d6a5c8c0c3044d2e3618c868e9717148c2e44b69863646ba4dbc1fd03ee25ba49fc69f0d8524ee02580a69263088c2e3492b884a4bd248dc64d0c49245627f80c892171aa41a647c789e61f1a0ccc54303321602480c4f3097123fe1eb86a70d8d23ee20f84fb097123e6852909d08de425a477d1430fdd238e34386c291bf133427985490a7a14ec25f48cf89e614da460c1fd03ee26da45fc4f30b8922ee25f84f309b51c1638289fa916b03141f448a986ce0d52450c101025d227e92085c69137000c47c4897a2560e3a440c02700520aec06384be903b030c062881c90f30bd4438c1e907cd217e3ce927890b300a400c813490ab009c1f2484583e60fca41fc5230b891e9e3d387cc9073109c25f47f58a461fd241ac30b0d1d208627f82f7103b0aec01584be903703c429b48198b2615b240ac6470d6920364068bca901f2da43238b62901b191c5e148058c8a19345c648018c8a19345e247fd8c8a193455947f586261a3a3f8d1050d391f2e28c87c789fe1a3a3dcc2cb03011e26061822e8e97190c5e4473f88ba17ba316c64d0c591cb61dc8b248e3317e43038462848309045c947178a3e136a389c44504cb09942f447118c8e1ada387c1df01911c2e12e85e88e131d6c86c470583f2264a37bc1ff128d0bce11f82f305751bce05980b10576009c0cd46ed8d3e1b1a373c1df04591b468c386b68ce30bdc33a445180a61142337c1ef029d196e03e87888ca313dc96c464f83b248b22dfc2e70e1d164607d881889e300e427840bf83d602fa01dc0e50075059e0f081668af3035c96a456587761ae2294c0e725b514260f2921a821f07ac08744e383d6437a250c6312245115e17990ea8823012c134440b897612e429d84190a9d001e2f680068803141417b80c886bb064c102434d864a0d5a183c3cb0d890b8e1e8879885ab038c1ae42d38d360d6a165c14d2422060a151c0e70149002627f82f70c6619ca003c007001109ce28281f10d8216a211cc23904e50a36027813684d736dc7b6401f803e4b94797424f84822e443218b968483191c3228b8a821f043c2bc423b846a0b9c1364231808603fc0b48130840b14ec2c041db83d604e20c6c69d0fca05062ed802c827f17d49864117821e15f41f240c187ce48c41f040bf89fa15ec2d440bd8bba12b431b40af8116018c1a9834d04821a74213802c80cf08ec13f40578cde031c338403b85960076026809e802315845db4005808e124403c4003818202bc032806308da00ec00280110006015c23c803308e611dc76e8f0b1e2a142414a8d951dde033400e8531113e130478d85ed05223b6427886f72629007603180650006001401d801100ae11e476e84771e2a11cc78582951dde14246ca80cd0066007478c85c31d960a440d683951db100762c485c700ae11e403184771e2a11cc78585890a26019476e82951dde14246ca80cd006602f405782911db2007411381a507290076031806500ae) (ReplayFast.packedGroup 6 0x11647b68f5705be02aa90ed21d19cd45de6628ebb08f23ada759c0f30a65159e24391fa83934ca40f981c90b8e13dc02881a9034a033c03083ed0b5e0e7c0ed83a72666159c2958487264245dc75988db0e4a1ba4035855719cd4c861f681a503b64ccc0d480cf01fe04bc0b593210dd64ce2990c1ef07da1c9c10481cf24223d6c911c1ef07a20f3499092269d670fb499981a9034a033c662806b0dd61c9c10481cf24463aca999c1a9034a054409780ff266245da97cc1a525f1488e1fc8eb50eeb03fc911472b882a139c230456780c207cc0e485c7034a0e7c0ed83a707da16bc99981a503b606a404681f307da159c97e816b22ed159e0a880cf03e60fb42b387750e561c9437588db0412073c99a816b2673338c035c03100d54cd60c083f91d694cce02881a9034a04bc07f917712ce4cc60b2815b198945de0678ceb1d7600c40e6815922ee08220e4c1c90a953fce05880c50a6507260f980cf00c24cbc0d681a9034a02341f685af0a7e171c2718cb31c8e00c40b2806b0dd61c9c46d82091fe607240a4532f8306171c0bd854b06d207bc39c4d8189e63602994c1f30b994c960cd9133802a44ca991d32309f638fa8b8c1eb033538960f7814c996f38948b88cb6a64707cc80e5321817640ac2d6406183e6018407685cca28f020403f8d9a8e7b08dc15f873c9b9f03e46e75133805211321e3c02b00520f1a6e7c1cd02a606b401b914704110f1e19787e480c307cc89985c700c20eac1cf924903b6373a030c1f3226617342e3829706f6123c030840d264607c499083c7079a14fc0a7817ca6470dec27b848f00c210340f89321078e27cc29d817d25d20f442d643c78a8e048427b81f12642021c1e38138a64307c427b9321099a0e7c2c285ad07524c8a990c1f109ee0ea41cf93210b0a16b4991c3d50d820b8c414532189ee099c299860f19313ff67fe834120c944ce87785cc9b9f0dec0be4a198c3a4c4a4feca1912a207fc4fe45b78b6e373a27dc1072265107e27d841f08d5287650e8b59132e07e45004a1da64228740fb89bea64307fc0fe8956a63f106472c5317895e1612982c5970b0122fe2ca88bf0afd4bf66fa8fa925f306b40d48e8f03b63d8a97ac05304d14bbe34b85810b0a109c72c52ed89fa12da972d0dd0a911f1e29b84a909b1195e3e386570c6d4b7e1e7840c8f771eec3f552db86d2085c2065261a4c20edc96cc71b22ea0e2a96ac0531bd124b6267892ca5a74bbc35c515d83be021c078915c836f077c0cd401b836e077c0cd801b24b127ce076806103e227ca968c48724014b1615b82b3048e18da338c6330ce14b0607384f3099e028400c84b69c4b057c0ac8e24a57f174431c52b78caa18e2958c1591db14abe800834120d549a62eb9268a55b4bbc8bf4d21819a3482953d32707e53eae77e8fab1a814a9683785ed20c9463e0c3918e8bdf19042f7420381aa080c8bbd17700d54a8e1cf83ab033549e61bd81809a27344c2f68d38a4df1fdc2f45267887a4a6236cc2350db208ea410c633104113c606884f082cf03fc0b350e18d4643821cac0cd0729444602d9110a48f0bc4923525b859a4464891826905ee49f2925c051223604c291dc69f0d860bf4376512f8d3e44ba918c04300f148b67de8d5b02b23c3a336c6a50cda1b1290dc45d2101483e028844aa40716742e451f9844a0f528fbc65d24dd0f561ea83d3019147a62cb85c8a3af3a3c69f81551df546f62c686b8a35f030c0628674a34b18e422b85f8a33f411c7ee8df50fba40026b9c3b91ae54646042808b09b1462e043808b0b090d261a4869ca307050c1ad40a381c2028a8b9cde90b0945c60af8153199545a634c869106b1459e2ea825522cb09dc12451598b12171a4bdc3b912f5454e0f883e6a29f14ec29f83e4a29b02cc3c4514b80a204d282ad05516dd45267e3868ea28b048410c85c7038e043c2a550df863e4ac232cc6590c7140769988cf1266a32e248dc49d1235406621a93109fa7194c31c4fcb83c640341174911a03224447e5485590aa0aca7e7d025208e0b046fa4de98116437a6e3cdc7203a37a41618fd29b8f371c15f82c51bb9371e6e382c11f9d28ce1dd83b91465450e17682b6a27b0bb41788638a2730bb41594e6d816239b2899c1e702913f5681e8ded058a3f52891c23d057144860f38107028d43ae0f483e4a1bf106401650d588321f1c25b50c7897a174c20c85e8a167031c1594e5ba166396c66181591c6542ce8568cd702be3b2a856c15302aa33f27ffcfff145d429e21284b6a0eb0d6c91d835697af164c2c78bd69daf02c476b505b8a0211927fccff914c9415659883b716010fce1dc83f2a0a7174493e863d047a3fda81acfc321520fbc82f50299df634fc82390010f823ea27a9cf531d253ebe3548fb70d392b2e5658fae95830ee4560466f8cde05e280bc35b2027042c34e500d816602c41f34fff94e20a8455c4ff998120a845984ff78c7a19641594ff186420c8c0164fb7864e3eda7f1c04d22953f260f781809f8f02cc05a86789f6f0ca40164fb389ee14c2181c2e906053ebe58683bd15b13e9e1dc86b9230e0e327cbd0dd005a04742a54f8f8d360d5a7bac3b90da20e324b6c59312d93d4e7a98f029edf41ac82383ef1f51263e1db898e9ea705546a549af8b1e164c4d749b58b16))))) (q (q (q (ReplayFast.packedGroup 6 0x126a036d33702ca056477d40018b5e033c03080ab00c603f40548039000201b40ac815b080a34fa036c06d080a3332036c3ed02ca3bec1ff806d1e061bac0e782e0815303f403180ab00c20fb42d78095015205ac07e815100a20e9c097802711b503de000816b00c603f40a8854700a202ac19c812f004e040497a83670502110421e89ed1406062c4ea839f24b616144fa888f07f228147728a08800307cc030816b00c603f42e685c7015616bc236818b01ee47ec0004095812a05940ac8eee812b025466540f782a2014406783ed080a0fec1d3839f025e076c01380f705ca072c10387230e2a062410591391a3e0e1c69a418b83e6033c030816b00c603f40a885c70b9a014405583ed0b5e099c2b4857b05ca072c1d38207025e1c8c07b8715031500061b981f30b8e16bc00040a98152126e24d8165256102a606787370faa1bd405482e18e4e081a000c46d02a2014406783ed073e0e9c0ed812f05ca009c01481cb040e1c8c39487210de21d4439b8001083a0b821b9c94b02b202560ad8d3280030acc15c925b05b20bdc000927d012a130422642e186e600c40b282e11dcd126e686815b19910dce46d8d00841700c40b282e11df503f60f980cf00c202ac0b5806307da16bc10587250e461bc41b987f91096219c1d585cd0b8e13dc39086e9073e076c07e849b00a20e9c1d486cd24f204bc4a2802711b602346e386f91a0611e47e846f98582235c23c8fcc8d9b0ea41d381f300c202ac0b5806307560e7c24d80510d9a0dec4a3400180fa000401886f91a0e139c68446cd830210340978027223d1646013812e89370e9c2028181128d03f61cf8039012a130407e80f3063214ca07ec03901260af439b807d1296126c2c88ce11a6234bc22b80fd082a1b34688494b9dde332c23c8eec910b0094226486783e617343fc91fa909702ac3fc806303e6018493c83ab12951fe60f987f3891a17321b9c0ab03e605ac2e385cd0a8e014404584cd04ce10646c085990b2e0eac3f987f906e6212c246844c909713dc425839f074e0ea434a812f004e1c1c206911f257e441c17e852d23d638f48f747078ba21c1a1b9c0ab07561fcc1b98946909717441d38827820604ba3f9c1f300c6018493c449b807201a224cc665055e18e2031c1f302d6171c2e6854700a202ac030806301fe07bc24d84990116133420c8de91b02177c9088fb70d3a0d442068707a27a46ca24dc1ef01fe479224cc5c703de151c24c8585073e4bc224cc5cd0b8e07bc07f806300a2126420683ab074e04bc24d82f1104e46ca24dc1ef09ee1ee43cc85ac893317342e381ef01fe13dc02883ab074e0ea41cf812f0932126c1e692108b2300e439b884b0125126e2e381ef00c6173427b80c90f720f4476b4499815a488c414429fa5c20aca0b5c06103e64cbc0b5829f02c2171c0e48e5a890f07a41cc923e853f033c03080ab075605ac2d783ed1b9e0a7c0f9932f04161c9438385910b8e219c0e48cc4853f16bc1f680cf02d600dc055815f0fe6082a0b5c1f302d61732101c4fd260105ae0f98061265e0eac055816b053e00c410184870396074467284fb1c91121e067806101560eac0f9932f02d60a7c01883ed0b5e081c8ef872484070fb424381f30392219c7198e1d02ca072c1014487839a0564101429f83e6171c0e48cc3110a32c40ad8cbf090e252a0b5c1f30756219c23691fb03e6033c030932f075602ac03e83ed0b5e05ac0e582070e4a1c8c39087150de2303465f8031012a024c2e382bd098201640e584f70392152c9478ea11c5a429c0b292b901fa3a744a683850936126436a86f904660a7c16c82b31ced30360308c0d00c207cc0b581cb0b8e02ac2d7803108f201840f9932f03920b8471941c983de152c29f814882d711b48fd816a815707cc0d281a9035a4ca40e4846d015647ec65988671c8e11e47224ce583a2073471a4cb3815607cc03081a5035206b44338cb2833b15a40ce40ab873e02aa20ec2c105b60c121e1c41d089902ae99481c900c206940d480ab03e6171c0ed83f925a20f0c67148db8bce4bd23bad2e1223d0f0e0d492f908f23d7a172d33119d6056475d40ab83924ca403081f307da02ac20683a7073e1dd42e381a503b613dc2a3805101e611b40d480cf03e616bc8fd88db025e05440c0806303de0b2c8d5833f1ebe1a3429984cd0b0a0a1c2d686b105ca339423c8f6c85cb073c1728d7b04110b961e182e705ca3cd246dc1a503b606a407f91771ebe069404681f30aae4bf23bac1f3015606b40d480cf00c202341f685af265e4c8c46d8cb31af200c40e7877491b706940f988678b8e138c2a540ab83e602ac2e347758fe60822055c1c908da4ca40d681a9034a0184055854b23f6138c0b5ce45196611e472340ab834a0e7c0ed85af07da01840d281a903924ca42368405074e3d5c43380ab086a01443ba8eb522b605ac01888daa2b705440ad8165025e03fc6624eb5a4023dda46dc4352652072423681a9019e01841f685af02d6456c392820911b611560e78eb482d747d467340ab80a2115490e812f02d602aa90ec0ff0155219e028846d089a00a44334f5780a24ca40e48061034a06a420283a707da10c4433846d0b5e03fc8fa80aba2ee02ac0ac815b19d502ae067807d22ee016c0e682090e4a1c9c374921d0aae) (ReplayFast.packedGroup 6 0x73c18a51bb89f226228cfc3dd0f31460604d84a49c93392485f517b82d614cc2e251738d360c94193819b22e5300e224844f009a135a600cc01180619346034c018c8a191c6004c09980a302c3218c08997b32f469a468b89f21a2a8bbc325021a06da3fcc6a706ae1fe41ad51718bae176c15d4ed1895e1cdc2a1813100a201244354e718c7a18dc5bac2f70ced1f363e6867e935339c45ba85631351362e0e08407045535ee7688d7b1b154586077822ea2b70ac412442f985f209fa8a8c18703ee0edc96c8770a29f1a4c19b86ae986304f461845d9893a1762312d14f149917662ec8624a29f184c525513b9c7a1a5c98b5135a4da0e047985117877245fa86fc1c7074a453a86ccf6f233d42de0ac815b195d415648a85e1224a005c0975017895e1cda335c6a50b3619ac36150138fce3fae3ad838a9cf713f473d4edf80a221642274ed1811a35ec76882c51dbd3f4e91784629f3f005c0138130972302cc5c84f9d81c602927ccc04d24193e4635286c69f1f46ec3634b41876e0ef45a04f5789e612da650c08319413ca605680b704593c961508e0691b3087c89a462786ea049c2a5869b0a7a14fc46c43898c4e239c1c44cab863e437c6554ee581c6028602480a0943b48bc23346e3943a08ac7d443f5876e436437183f49da72f5c5f54eb58a1a1f5a74ec02b05660ae417b80bc9d2312bc90f4e8d8bbe38f21ccc399021d3a0632a86c49cfb110c2a74363863e0d8c091833c808b013c022817e90430b5c1d1882109ad39ee20c84be922b00a400c812e80cb022c03282fb122939de04584fd25952f862c58e9097ab2f542c78be09c4f07ac7404cb9a3ae32e47138163199932e60ae81571971397e349869b06b13946143840c9c93290c23e8d5a9c8f175c2e8861e99e301f416d82c12275131e24e84c725f50f0e93e83c30c6d01b60368cf087f30a841fc4e4583e216aa156c2ad0c7938f6257863c9c6b07dc1808f991f3a188c7c84e3389b2387e073809e931f1a64348835693130bf4967497b92f6263c1dd83bd13111b6607c83410db138762679293003224026e7c0570cee13fc31e4db98952493a268c4d125c5368e24589209b3f12346c6c4cd0a6536061b6840c9aef17442f444238bea478c09f861f084617a2584c0f3161109b61a0826c9aab18bc595c581097d2c9e36186910c6d2c26178917a95f3006403c468b8d1614da569c4cd1cd92b26210854e89d7140c235430389d60c0a084c1092025218e0f886c10c66218a563c7e52565002e005826c884b13f42124a49828a0d62138d11704e1073e2668d8080c345841f781cf00c117ce2f992f69487290c6aa8477216d290e23784731ac9018e0318d768e5b1cb45af4a3f968e0ee458b42e585ca2cac1db8afc947b2be45b083b7164d28d651a8ad3077a2c2251ac3bb07722b1a519c2e507760ee45644997932e28d451f83bd1491265e5198a3d076e290a4c7c97b131e265a4bdc97b130d33c67d48cf102ba3b0a6c4cacb20a92c1e56883bd160d35f60ae816302ca387a6bdcd7b05860afc6c64d7b9b120b047694d319af234c40318e509a630fbc0318e7a9a3f07840a44d1d81f24442688c59b2451342e02481369a13014409b4d038832113a680c2110b8d25ee4bd897c958b0ee41dd8ac4969b04340cd4b1b81da48c2560c3bb15812b9e5738b1b076e2d32672c3a7075604ca46ccea70679234e00b802b089d23363b99188909f060c922817a905f20bc42748ad8542081e1808206905f20bc46c88d3119a22b445cc2a10116021404480870122376c6cd849d030e22e2670c44123211cf67468e5f1cf639cc06f873c831306242b24ccb893a39f42b64cc98d2e18f2265c0910995331690a863a997b3e7c0ac8ef2994b05547424ca189ce454221cce3908724642055ccbd015530366068cc519420afc6524cc585820b0c6814829817202dc41483e099670c4c16b4ca38116022431e49af873e26ba606cca31a020b1468e4b0b92421d9426b432f805600a419747f788821fdc9404ad580521504504c58522e215fa253c4a70b2a15fa502c0890116481a132c44704c927d62ea825725011ade1dc86b707e527b6305910c93ab0bf431c49b581d24b0a4d7c3a9105125362699256929709fc14d494783e2171a46bc17b053205f2295c52b04421732433c9af136a26fa1afc6a906bd212e2eb86389093175c33086388ff30f7c0a44425884a15dc25f47d58aee16923a7c35706b607b480b81488e6f16140ed857e8e53342c23c8fea8e4f005c8f847258092029a390c0e904511c5622085488df7141427e924e8497016402d805f19a508de06b82db046e00d415f83050df6092a051c93f242e44b2020c04101451be6028854887f30ef41c440a98bae3f4a031c3f900c602a237ac4cf00924a4a375c101020a1602366c52309a90ffe329924e87f306b4054437385ce09c219cc6931f1d0b965b38b0b077a2b52003c4ef000d0b8602b86730a0a1b1a140c2f70575082e27a8468840f43641db918083170f543634189a64e21220b5c5c501e2171a07ec0fd0356069c6dc40fd9b4606b479440ab815635f207bce4303523952055ce5703523912054cdb5034e367a031c1ab1e4900fe01c82c5007e13c2000c3ab07520002030c2070e4e1d3a000c06100c603f4036800101ee)) (q (ReplayFast.packedGroup 6 0x3a9a196c00306590636001818ca357000c8d552cd80064b3295ac003256949660019258841b000c106525180064942883c003220d46ce00191b284b3000c12c40c980060322872c00321c900b6001802ca1bb000c86e47b78f7e1eda9d7c28f0d1d0de61bc90fca6ab4d5431e53ad8b2e49ea799c597260a3ccc2c14e918caa12bc74888f7258a1a4417a8e80a7570a8c05280e50d1d4ea688685f8a74f19548e086c30d261a44353858125524ada9d2c6550b2e4df49c091c10d261a9c95b92a926094e8e1508388a47f48fc2c153a18b060eac91f539f8b2e17129cec59726fe45ec34988bea7371a949bf539980061a94335818aa3031a9c9bf4a4b8602292a185c00325fe148c2ce830b0d1e19548c091f6a72f08642e653958d2a1a641908e81223e4ada140c2bb05020bd436242d58a4620fc2e684a501c60b5400e8019221546962eb91a4a72744348d2539186de43f292fc04d05a920d60018d1124be20d29bac2f5258a48843ba521fa43e4dd495b5355a4421a72525c3b11495488634990a726aa48829c7c5d70cc218fa9c6d2ef0c3d4bce22392f30a9d4e2e053883d0092153a9c4c0a7107a012c6bb5387a27a039418e5385895e38f431d85d723f94e0e28285aa890f12bc71e84870b054e062cb86970d2215fc317937ca3ab000c8ea537f8006165c6d8933726f949a63309268a6fb165c361537b872218ea9bcc00304a63a9c2ee9348a6ef0f6433486c4a6db4db40eb53758bba4bb29b9c66112714dc61bd840ca6df165c2e3536d8ede1b7c6b146e18f16128a2e0c6e10b814dae0ef81b5044d342e00180851a1600b486e936988621522084c1090291033617480cca6cf420480085ed21214d962c7908ea6c733bc760815d1f353ae66068dc702ba35ea492c08300fe3ae244dc69b0a9d000e44d800312494d861db8d7891371854309889a8a5314a40e3516fa2de3c12957c5591ddd23c69578efa8007184c30e800311e14d7e35086ae898b34b42628d32a6bb331c2398ec8a6b745bc781439b8d3a0e6c14f45a78b4e18e29acc69b0a95411631b863d05ee0a7a6f9ce2523c21bb2387c0870e1d378e8228df301be378a822c0d101a641129abc6c307d5369e03e80831b4d35fe03f8d7ea6ab15dc27e90a6a6a7061c74f5351816e0e841f3534fa17e19f482b534da09a155c82550598aae155482c516fa2de15642aa909ca2df427c2ab90a89d874d2c76144ef80be13bc8b7534b9de60fbc77453498d3a4d162a1854100594d0e57f8b6d076e2cba959c69725654af636285ac806f00dc0d592bca67f17340f285c4a67b174499dc6651ce14ce62a391049997190c66553378d8e171c85685c4a66b1a8c3575205818a12da385c5d10e153f16296868e9e4f03043644eaf88ba02aa652c5df055618e222ac15d1f8907560ea81d3039a076479341d588aa072c0ea8ec488ab11547574b4d994a34d24fcc45722820d5a200c08908010e5e0f4839716990336066800693e302c4062853693d327a44f889f893ab0bd44ea434983c60ff411640fb83c60ff411340d59f6e0d22034c0fb03564812019c03301aa057c034533381e614da604cb830ac2267a600cc0118114cc6040807d1bb123be47787109e03154c2aa8f00803b135c00e84d48bb3061c2ec532f87620eb44f2532b8406099c2e253298d4e165c363532780e60a6a991c4af249d4c867e985f8a5fb1c5434b9280a5f30aac2ef8248a5ef110494c5277830e1d62895d12b24ed1d661db875925612c4e5608b12a5df1984927488580262212261c0d3098538a60f18f8e997732ec0ae8e289963056c65852e3810a0b5a96cc2fd07cd3906720883aa5a3008409752cf876203a48e752cb8b8e05bc0f092c28ccb199492749e993e227a2500c25104b600b24f8c9f114020ef44f546db83aa074c78144c38986137c36d52c382d6089c2e352b981c6089a959c11102814ac61db838a93e30ee41db89f09e6b07f41f94cdfa0d240f433e906e8f833d0c7918f351d621f0466f5279895e135a92dc1fd0d6d490e2f48d7725dd489624485e8a3f707a47c751bb85760b5a179c28705e60b5a8cdd133141143667b18df503524362379c6f305ad458e1d883ad04ca209a51ed0d704fe0bec95f4a35946a28f2086c10d0341451e1de917e97c70ef435c4bd797ae2f8a858c11b024a00b2856c0f123750bae0ee82ea91b30dec46c426d85ce09b26cfc4f31b3d2b562558ad4883b034420e4ee583ca48925bfc223265d1afe27386be8d1703cc34544998bb61262035c0cd00d524b6279892c8ce313fc33841bf837e3b920f3c07d228d068e0f381a2929b039c4a647198d421c62564c1572159065e2d08196882f105c5644b7b96fe163c5bd50afa21a47ec26b4e4981c6495a713c57b1c4d3636097813300a24a620bac1751635002e38687330016490a6a9c297208d35462798d8c85d70bac8cd409381a2458c04942d38d260b4a521cd51148611e423a84711aa535467248d5108fe11ec6ac4d51a15e12046a84e499c9242c2006c00d20fd49162c7932aa45306f426b5223876e0d0a90ec59f2451485e87c84f7016216aa8e2c1e523892ae61c090fc95572ae43098aaaa3130ee48c493270d7147d60a490e1029d1ce639c92110a9547c613d827d0ce5479613e88a8a3bf191c3e651d7a532) (ReplayFast.packedGroup 6 0x49617d86c4823733843fb928102360494938529184c24a44943514b99c2049c8a553e7a1121a34823528786ea4a1a9e7c323064217a4219844500594ce695486c8a633338422087151c424f3a8b9c54b030605fc29f8211029d452e220870513f650542a7425999c24bf438a844104b21542522c1f914893b965cf850f17693ab621a8ff096a704a408e927093d74f9c09849b780ae4242460d3190739109628f854909aa10942e246f7936e1bda382d28119c24fdc3fb43d593d623043828b528797119c210854881a70f2c1ea403781a600da174c69705d1369e34a940e9b17151c8a54d558a46136a678c41b267132860b98d8a95a303c47724a1780fe369a4fdc53d1d591b6602e86d8872b00c41ca4863865245ca281c05f1941109e0688cf08847140c21140db8a0a218a030c0db00c10ba62138d54800f0ba40034707940a1c1a4f5c9fb129e07fc50b49df93d607e456846f78dee277aa19c693264150c62d692c2a85f006404e8051117550b613c8248a7c74f7425c80c502724f8aa07c69b281e4c12992c0c526494f6e35293da831b151c0c6542b8d3a1f942a3920ea8531a6c29f853d1d4e0cf2a11d4230a914f6e0a093daa6a302e49a84e7d8d363ab473e54278a76165c98291fb0d8d39f619093c31cfa3fc2a12c59723d238a671486c6a84710fc21793c32781506e9fa941aa50b0dd49424259823e14f412c54218296474c29f854aa83f4a6494d853b117e504c21784b8a6af00a425c4e4d844639325f9c4f709f24d5a4c9c64517e526064e489810776264aa0ecef302ba34d2a0dc4f90ce9506621b84da94671a5c34c8691022207bc0f686c685cb28cc172541799da47a2a0ac53f04b1504e9ee928ea81f165ca0754119dae1722a07c3970d8d50369a281950b09502e4c7810894930f7c5245409a57e481ca03c667096d50160818130a807042c1ac540187ba197c3cc53ff8a7e4fea9fed3450afd4fee131825500594f2e86e93caa7f30f341aa514b820a452a9fbc5d30baa4f0a9fac0b3018e14d29f9cced0b914fc628285c49c2f14b428e92269a4301b44338e171ad23c646908f8493fb0da41e7814506a926e64fe81f703fa26e296cc1e925b14fbe2239270a7db34fc747815f1f514fae27e801ca7d3149c28c80c8845b02d4062822ca7cf449408151358d4e0f7c89a53e59cba00729f1c20509fa4f729f0c16706a9415682a8826a7bf4b1431d5325a51a4c9410253dd8a761cda9edd0dd0d3939760588e5ca7b314ec34e53d78086153a8b8c2f522e14f562a08543097206dc2c153d38a964f0e09693c2a7a34f3c2a58549086242c29e7c53d21ba42c42218550a79b16ac0f58584a79742c42a54f9989aa3e6426b46f98df2152a9e4cfb706ad3f4e27a8fd2a78f04040d053c5914e141417153c3823e00b29d4c22519570d9c18b840c86db1aa413e836d230646f465551838652460a485c3c506ce242a9c9c0ff06b546f612f8362a0270ef48de818720254dd60d7800103654dc61119370a55b148c2e64b418b262dea589c13d25592c0e093928e919b0c044664adf852605e2560cac1159a2b045a08b0295832c4c1db8ac115bd487e7818d4b02b23ec2897d3a9249d408e15088969fb74b8415c4fb383fa307e0488c1e9d0744cc0014d839f661a3a48fcfdb1b06247a4cec99d0c322e2241ac5a51f1d0c2e34f86551d0224fc0f8830b0caa394c740921f05ea20d244bc49d030e225c2b94b818b3a3402185c59b06152df624e8be09673408c2b94b0f9d021b0c9ba921e95bb35ec0ae8c0c9497061c741499d933a44bc5c44a078cc2175c97786a527250b8617086c4933b267487e8377150d267655783a116722e2487e8381171243f41b78b8114962e245bb889f21fa0dbc5878a07133a2df456e81f724ed4f0686e854a913f14ec94793050b2e227a9dfc6eb1b194ef608483549b0707c46c183e0a47b02cc91e50f79fe617227c5c5c91fe63e3a770c0b321ed17c62fb85f10e9d3af636481e3018133b605a80c5044d126e24d8ced1f16057475e4ced893633b276acd8f1daa0b0c77050eb821e43aa9ddd1d50c7d292e1d58a4aa1d743ac36343d587a220a41ea53b78ce61b2289ac59d0d8d43ae18a90ea9c0f4a4c2e64a4b874a2ddc9db913514951e9e15086431c0e1e9c6b14f9b878e11325c3c0951f35292e9db899d16722e1c45b8b0f15ba0edc1a187570eda292a99bc69f266e24fa3aac75506852e065878b3917022b744ce93b9876e07fc98ed31d06854ede1d78aaea76b09e498d53b3865e3f4a990c6970d364c828a2d3370d8514a68a2926d024208642a885cd0b8e0134269810f0a51292e52583f0a3630c5c8d853b181ca0292987c0911b7d000e001930e8803000c200470f80061c3a9a4c00326914d160019344a567000c959533780064cda500c003140142c600190b081ab000c06a5173800645ca856c00321592da60018b688c4f000c3134e77800639da0a0c003028132ae0018caaa2bf000c8af4ac780062b1a96ac00325a92c260018b089313000c4c44faf80063eba938c00324e146c600191b08317000c0c540a38006028a383c0030e0d4b9600192e487ab000c1ea51f9800647e28aec00322b947de00191f69bd3000c6f44f9780063e5a7f8c0031fe11e8600187a09f6f000c7db4ea78006))) (q (q (ReplayFast.packedGroup 6 0x343c98f9325081540b68168bd0a893443c19e832306421a6434a869b07420eb4a0a854b177d50563008d77147a511498a8047281f44f414d522f947a5114037829aa21f0e9c1d083e3245e36249ae8601221d4d7602b8c0118f948be19a910f0c0217446bb86ab2855443e5df83ad074e0e841f183af024e04b4115824f23a6029c56593c7248e01e4075828b1b121f72830c0c7016a346c18e823f053540be917910f1ce9241648293450b013b1e9ae8ec6916303d4064478587c622c2391c7850e45404e5e78ff6a01f2b644ca9061148d3fde58b894b05f60a6a4a1cb1b0b9919d633a89429caf28d48354e55a01e003245ac0c71169250e04483e3126a21944618943127a3624817480d979a503c58c480187c6315a3a5d06f0e9620044064c799b12300400890aa98e709846bb4b598bba2c8e74e8e5495e32c8c5ac83b715e12f4e73880c726292f3e05980b50ced2f0602b91d50c6202e472b4bb58bba3fda58bc2f106391f6e29887db00e6060a3a5cbd30e962f3a571c0f30639284e58b8bb514262f045d8901315c50fd65948b6507ea2bea609ce2f0b462f5c8544ae798f22ddc609847f18e52b3e5928bfb16be2ffc5458bf095872b9c56783b907762b0a50ac1871429315e62b941517753b967728c76980b1a447fb42b5980230145b282b515f5511e149877ea05b14bc869902d282a2f3217bc63d05ee18da81dd0d3207551166bb8de9208931ee5eb85a318f512c64fd8eff141212c42054e419e523902a0ed41d20d5510e5c890f30536182c13f4c45845631127d8c1f903ee2d5a4efc8f11ede277c7d84c4587aa3112a20c01120d550fe06180b112954bae86e94229f571a5c65190dc8ca747543298b04997b0f8c11589c71b1232f2782c9bd03fa2652577c5b70b462f5c5778f048fbb3dbc7f28dff200e413497587dc8b530f8c81585a89423090483748c7827a2bfa39fc73f138922ce02b88b19b1230048374895a87e2842411c3e31712271c6c4856320d504ee09d8817a14a352c23b909c90273fcc29980c70566403a2d4d2e9017602dc11585a9102632f47d58895116622c446348139006205c41188090ff6404c4094acb99324f72371c01107c641ac56586e2a87f2c545708ba522a22d12a1ec29314854c36232930d1242031c9ef4acd91e23dbc5664ff79fee18da1e1cde91fee0f0aa1dc55f12fd25f67b788f112f93bfe0148efea48f0f8c127806d17ab25ec5ea50b3818602c418e4e2d87c638b44f4877e9dfb352c239909c9d2b030c05882b3015218e413f924705352f562d188672151252e18e894a95db18e4574c45705352b5e5ea8efd15ae2bb474a8ae8a0db219c836463f88d242cc31f4d858122061c6c253e18cce1b22525ca4b17ce15844e753bb896a4f7298ac2b31a35441e50a8bb3163217645d04eff896a2822721c5a31c853bce9f0840c9da70a4c24a4e578bba23b488786769cab12b431e49938c86264a6f7cdef0b01390e8478bd79da6162c5eb4a4b9446273c57f8b2f17ce292c5ef4b4d969a3bca660ce3923a926ee4dd8e1291e713dc299477f8efe3bfc239847d21351dfe84a8d4508ee424a0a9c1530efd1f26883868e82a733043e4815311e538b6055877908e603f460c8e2d0352390a715d3011ce133060aa8e2b1c5923ce4798cc09c5b39542398e569c57057c0ac8e2b08e638b295dc029089d335e78a92bb19ad4176699905d08ee415a85bcd95216e36fa8d6c2b7049140ee5cc8b730a1e2e0a311d0cb21a2188c81d5061827a35ea137d31504de0b748304eff9a8e11bc6a445f78bee0a6a4ddc48108ee382a370c6e10e050a9e09d82a6934b11d466949a1934a26ec28689a08c7f443431f4cd1a21a4b2493e477f99a250ec3bf4d179366164c4e84c0992ca295451d8a4114ae292c4ec477f8efe334a127ceff181109061278240934b142c28889a491eb168c47a4d159a2e11c468a50159aee37a4903500f8a6613e48af80bb277518fe964863e854f42041538d3e9a37373c31c48f5900a423a17bc2f7056523b631c863b01164752475c051280922be6868fef08ee3fb2428c051089d20c647a88eb115e214441888b911d9346668d8d1908ea345a68dc4790902403a5c2cb851a35400e68d901108ee405277ed06d1dfa0d04801500ba59210a2098c029003204c25c2d00b08e640425bdc0b3018608a24f9c9f30b8d2d0635491ac900b2d045bd858b1709093e1278804a87711f42398f0ca873158c4b24f1d89ee171a69ec563103d232632287cc801b00344648f1d1a793bfe2af8563137904ee09d8d3d08ea34e209dc47902752f5677f8bd4a86f4824964893ea86b04f457b51e1827a2b925cbd1e11383389436347b7972e41da39fc73f12c227043db898aa82b2c5c1508a508f6f1edc7924b9b942a26b45db81f9189520164028b9aa76f3e449db4aef937a04f4577540f8542294a9c1d1af27052fa62858bac97ab2fa42c98bd49dff162c5ea48c9919211bc69b4ef981e214d2774c13d1dd126de60089b6972f34fc2399080848309045cb4ee99dfe3be433e8ee8a1d714fc875483fa55a148c41f92b9a67e4ae29fbd1350d4e4fdc2cb937d247e13fc25c8f330052066a9fbc3d726514a06353937c884b10dc212473f938a1cfc4e0483f8a46129441f47d38fa6027c3fbc5250b99) (ReplayFast.packedGroup 6 0xa2c14b81db09ee1f7429984c10e5d252e1d383a1160a184c8a78a3507c62b9a47cd0931a8a11e484b48139f921ee2317cb051dca00fc582861304f20e9c1d083e3075a0ebc19a8a3512961b3c889862f09b22f4c566462fa2261b3c490862f159a03b427985330b8e1304145829703b61f74397c72f08e24192397d09321323f846fb8f67200a3eb402f872e8c5f24840458043179e18bc7168079023223e40168b231025252e51a83e3129639ec74e863b08ae3c849624e9da02613e42ef8e709cf70f8c51a894b18fa13cc72b86910d5d395e31c8dff08ae14cc079829a9bff18e422b8fd5053531f63178e2d20252c1613c83a707420f8c411823f1165112e2238eac847f0eb41d08c7d0ba208fc19e869b0d2a0c841919414847f31f42e88279007e0eb41d083a7047e49f49038e71179e2c5c22b84f90a0a0a6c88985c8847f014419a8c7d160a09e401f83ad07420e9c20c844b099a12a42578acd0ba237fc7168639047e0abc14d90b3235643cca084e2d8ce2373c13a82489bff174451e940f262931f613c861e98f72d644284b0584f2391c30f8ca3088e10d47f8833d0a8e2c12411c279074e0e841f1882300ae30046c48c7c904709e4639861e84f31824411826104f22efa63cce3309a909e61d383a10c1209e41d6867510460cec2114c138832073c73d93f3097d19d605c80bb0ce9208e304860110462efa5eac1cf221a3c1c40b4bd381da23cc2e348238c0200fc30483a710462d345ded35906792d360938943a226250a411c3a11b120f8c411833d22e60c8c0a58b4d138d208e1d0812710452b3688985cc9137226c19e4801a852153a337c47f08e2351a258c66f0b9109e630082790c122efa24cc5d70cca4b1c31e427984f220dc211d4290a9509e61d783ad007e0cd419d83a7074220dc313812d0962126413c880107c6108c51a8acc900320dc31385d7074e20042a385f3249e23dc25484cd0b8a472c2e64acd8e4e418a211c03f106e189c19d812d07420eb419a84b104f212641d3860917120ebc2158801084520c65d58a1f17f6296c5af89c703ee0c0475a4423885636242114801a64a37fc14d44238bae0f8c2a486930a7644bc331842322f623e47f985ac8963175c41b90dd0be618e422b82b3227202cc788403f874e0e841d6803f0676094c130825f096238e441882b9278228d44004a1180ae2842435cb250542296a418c4b1007e0ccc12f826104a60eb41d783a1074e20c4566886b241a284e2278691164521ae5bb8a350c7e0f8ca238e1f10d6284a566c03f04a6097c19d89df9f56152a467d23727c920c61308253074e0e841f183ad0c12175c17b84af106228d460948319c72097c129833b278112c601f8261074e0e841f1852f146a2ef41d383a1075e0eb401f8261119e0cec129825f096220c444293c0906324ec297854f251a000c29e853f034202ec794883108d60a4c71644b1875a0e8415c83a707c60ebc3048b891b1240b472090dd0006113489984b118f5233e1d6803f04c214bc12f825306760e9c1d083e3119e266c4ef935c8c7f4c342ee863e93bf3eac2a7499b889a44cc6f485dd17a5233e130825f04a60cec1d08609106e175c5df8003226637a431e8665223100fe8878e39007e0cf434c93cf007e0cf48878e391cfa233c34a86af0c3d233e30487c78c022efa371d013262a18e489e8ae8807f0e9c1d083e31cae266c01f80570dc6184c7178c011b1242aa371c03f0742266c88783a7075a28d437188511d3a2002371c6e3221e0eb41d787c70d9e01cc26d88cf09b11f1e1d383a11cae266c1d68a3507c61f1c4a58b768f8f0ebc1d686e30246046488789f1029e387c26c84f310360602371ce57007e015c1d3899b221e0e841f183ad075e1b8c3098c788dc73e7c09889a923a608ac4288dff00da1b8ca1f8ad70d5e04e43498dee807f266c72b910f1c7213041d383a107c60eb41d78bd50232048c8ea89df1da21b3c118807322261f1c7858b23005a214430982971c5e362401f8acc9da3443c72b83a707420ebc1d6899b17aa048c08c89df1c72475414d90b3227a053c87a818097ab08ac8e989a902623e7c7688ad700da010c03c8dff016621442e8931495af0f8c5ea499b9cae443c1d383a107c60eb41d781270e0a04b408f899b20da2b5c622506d8d9e2c6c03c8dff09ae02c405a8e5d0862151c09c8b2a95af25ec8e9822b00d9266e8e98e3907c647544ef8a3513361b3c58d8079052e135c5e78e5d092e12bc8368cdf15ad266e115829b00da326c89e831d264a397407990af0b6e04ec4cd4fd5a27a4c926ffc6cf1636136a660c6cf1fa900fe1198fe519821b3c14b8dff007e4132660c81720c24ccc14d49dfa1ae33024bec9df12f9330666088ed05f6346a72bc3a707421824a2483e31c5e180472b47c78f8e136aa24c3a707420f8c093824f1b1241aa992cc9b063a03cc26d510fa21e3b9488786130a5e0e9c1d083e3264a4d7651a8bbc92971dfc2348467018e02d4015894aa29f453c2a44ee5867a1a543574bbd9dca2ef27eac2971fa923e647c935d212a11d4849535d88e211ec84d5325874e0e841d7910f0c2628d41f1812718892f068ea8bc1011223b2887c3a707420f8c1d683af221e0cf434d8695064651247ed8d8926ba18045c4902d0a9e343c5048c7a9a1f)) (q (ReplayFast.packedGroup 6 0x4fc016823304920a743388d890a06158c4dd45039a96401c8268fe51d263c0c8518f6d213a035c01a82dd01f2074c2814a13866e00fa4e8cadd287119d61d68674937727444aa898d132a26cc68b81871f4d250e85b9347058a2e1a459cf0512a91f76687919a84df22bc82e9003046a09bc39886d7027600e48e4413b937632ba01fc03f0c3600fc30c813a8cb30e9c19e869b0d2a1a6419083231646328c822802d095201bc74a8b690536435c32c827e827704ec01f86e38c1e2efa2d4c921261a00ac5da413b827600fc2d486190dc61dfe97f86268dc716a409d8127074e0e841d786e30efe0a4c19e477f87c639f46c48e408dc70e9c09d8127075e108c9748f2902f1194e8c888008b5300fc09d81270c1e16a444284228b53049c2a8413b807e186c01f86190b5200fc307877f0ca60eb41d786e30a4604ec36780471a06135a09dc03f0276183c3bf86e30a464bfc1d383a1075a22cc2d48b891586194c1f183af255a2e44676925f09ae1064227801704be09fc19e829b0d322da474a8bd48dc70e9c1d086e30b5300fc09d877f0b524bfc21145a98ca604ec3bf844313f616a40028293015a3fc419e45a9874e0e8409d83af0b511dfe01f861b0efd16a62d484228eff194c09d803f0c1e221421184488d572b1c19e4653807e183c30c8bbf0aa204ee01f861b007e18641d7877f007e183c3ee8653169a00fc459877f0c1e194c19a83ad075e0e841d38b8900a20f8c6c486ab00561c9c29187d3161604ea355c11f00a21aac3f2844d25fe00b2329c77f075e194c3eec13110a1194e3bf8051066a22cc01f811f0a8e1f748778079015a0c6c34786531f8d1f763bf83a707422e241d7822b11660f8c6c48f0b23a6093c9238817159613349ee477f807e186c01f86190fba0ebc3bf8131007e183c45983a707420f8c5c4894322262c6c2e4905b158641a4831846f20c9250e1d383a1007e183c5c483af0efe04c445983e31586119c33747dd8efe00fc1d383a10c321b8a3bfc11f029622cc8a783a7074200fc30d860f025a0f8c3bf8d89142650744e3477f8efe00fc30d89431166453c1d383a1007e186c3078b8907c60eb46c485490cde14f4986477f825a22cc01f861b0efe1f74509cb1b052e452403c47dd874e0e8401f86190c1e0ebc08f814b19791dfe01f861b0c32093c1d383a106760ebc115812d07c60eb46c4877f0d9e0a2c14b8079016204e43ee477f874e00fc30c83a11b12186c19d860f171204b408f88b307c60eb41d785a923aa284c476863708ae248414d868d0efd284e34392c90efd22ce302803e8e5f011c03c46e39b120f8ca204183824e060c0bf863f83c21ce2120ca1128861fca01fc241007e18744be424184820e9c01f861d07420f8c45986e3007e10fc31f833b04a6277a31fc6e3007e10fc120861d0e5e18fa508c07521de252a4bec615177d18fe371803f092218fa3a5d2e908451cbe19a811f0a8e1cba371c03f0c3a09043718057074e0e843c246e3807e1854371833b10462efa371c2410dc600fc1d783a70e9625f431f474b8dc60e9c01f83af0e9625f603b80750926252e99f82270b991d2e01f8615177e0cd412083ad075e0e841d3812d023e152494c874b0d2e14f48308e7118fa37fc25b48f9825a4baa371c3a707420f8c12088b3007e0e9c1d083e3075e1b8c41188f900ee08ac6c48293067a0c8c14582970022052c4be48f984821b8c41183a7007e18541d083e3075e18fc1998a350d565104942817f1e5208b477091b71cea03c4769463f875a0e841d3863e9047226c2a7825304be3eaa371c3a7007e0e841f1882315861b8c03b94408dc70904355882306760cd401f83ad075e0e841d386e30232048c3a5802b0bbe418434e846b1ce2441424a8c7d11ee4b5c57646e384563e7c8e980110dc650fc0368ad70d2e04e46f748238676090401f83a707420f8c1d683af025a049c2a492990456474c34b853d1f56208c6c485a30456124c577482387c6168c036906112f6219c235916e8e972f04371472f8d561a74312c5df178109e672e923e8483182c01f423fa27a0c720edc12d25c900fe1d383a107c600fc13c81db1582189411f8a110c260eb41d082410d5e1a4c34a854b067a097c3a5424186761cba11fc625074e0e840ed8ac104f20eb45c48261047e2e541208a4d27462c42312c1db1046184c312833b0aa22dda312c1db074e0e84560827907c628440ed83ad10460e9c1d08ac104f200fc1f183af0d5e1a5419e862519821abc34886950dc641847388c7d0c72395c22b82af0b9a1cfe87a829a8c7f0cf434c83210dc5076e1d383a107c60eb40ed825304c21cfc31f82b9146a315a31fc73f03b60ccc12f826104a609e41d383a107c60eb431f874b146a0a4c337c8f90cde3bf23a5d20d1426112239fc1db04c20cec13c861f1e62152a0edcb0503b63b92317cde909ad076e01f8b0504f2076c30983a707420f8c39780570c5e28d43a5462f875a0e8478583e3024e2d34a10862f283a1cfc4e1472f8c260eb41d0872f18f61122397c613075a0ebc1d083a7024e2d3435786910e5e2e4468d90f515d11cbe2e685c709ee39c413384cd193118be172897b08ba158c84041db960a3b9413c862f00ae00fc5828613074e0e841f183ad075e28d44a586cf22262b3410580ed0b8e) (q (ReplayFast.packedGroup 6 0x2684457813b200641747548fc11aca06b41ca4e95a2f603149614e938d764bb431b4e7b896e080c9f04e6d856619a493e4e57a5fe189c72b4cdd99ba46b272bc3af063e1a9c711827716da0a149414b6d825a047c5b64adf824e4a0c12989fb237a0ebc18f83a721ba3a9c0a191b51cae149c56f4e57a75e3f1c56fc6e715bd3906346829a9c5b44d48fb4e238d4e1fe4892874e8fe317843f84dff99462c8a5dac44d226637a45da4df785361b3c26b4d218b463482631c31f075e0d6c8cc8c629a574a0c08f812d23aa0c7c1d783a1074e14ec77f93c304ee092415788711c460d540f792490409148634b887122d249248ca8580804b009404580ad23220074290844e96474754591802c97ab115c88f913917aa0d52438c87122a61602681d2830d4e3a04729865528020e8418f83a7237a049c08c88ed17a6115c3ba92c50056340c2a24d1788ae195430d8d29061e44e40158d169a531a3c58d829a980b19546028ae70d1e1a4489c92b68fb7036432a93af04a60e9c1d787db0a322b9c34892b7258e447c06191c1052614243dc45198caa148c28c8d29256e1a4474091e70d8534a6963911f018616948e047db84a60ebc74887db096a2ed23edc3a7274a19549d78e531d4e04649d3859f0a124a143ed4c0595ce3d5c6024d17a5da12dc36480c50181340e72993a7096616845b48cf3a64e0322651c0b726a2328c0a49168999309dc62b90750c3e0a6c349849189221522660c53b2532282420c8afb27c510be21782770e9e092434985491c56031493a8e22885f04b408f86251946076c217899a997b047c096802d0fca076a63ec28520e931ee18f8b0b21ba047c2a54c79a0564a3c9dd93c298c70c7c1ab83a725060e848c68bf098af42cc8a1918d131e0922141c31f02320a0c19e43dd8d4e0f7413d83568a73191c29c452b80ee14ac79542838286460c141817e97e30d6c5eac23105352f4e8ea802d125618dc31e866905652db65b685e1005a1a742a3919097833b5c4a54243a506049c18f8b23278609dc3a7861f0d26090a5c3d0f30535275e0ff89d68d5750a4001869d224a1aaa5bbd02b27b24a348928ac696df4a0c093811f025a1a9c1d7831f16da4f0c13b87f896db10c44958c7896cb0ebc598c53b095e1cdc9474b0f8d4e43740018ac7028646d41ac83df033d2c2e35391d50d3a1d3c13b90dc868740ac1a14b078a0a39c2562cac516012c16305932096034ca489a859725020f7492e923e85ef12bc12982f7237a0c7c9bc9345028645a493d877527092b16353831f226a165c9408db1270248fc9a4800904a64592430c0d9074e165c562936f26fe05ac4308b9119da1a4c38793049273189c0938089011633242a5486181b2165c9bf939d1a021a4c98292ab02722182424c69324824c122fcc6a50cc2175c49c8e69109216742fc83e10c16443417a938e9093115c4244aff824e4a7430f418380ee060a57dc4370c3d04ae29d812b0e6d2bc629d8eff2056036435285d727b20c849e94aef86c2036432a83a7274a186c44e83a1066e2b9c34986910a9e4adc31b87272272435232bc65515ce1a4430d82950d1e195c73685310b4a02cc7934aed866e4a3a574d2eb0c3d27b6352866113da493a573c655161d2276291889c958b165c9c093ad090e2f124f6c9ed2349275e0fb89d681b303643078ac4959f07fc0fb8a1a958b0e9c56283a1007e0ddc6c44ac5875e00fc1bb8af7159e2b1401f8377143e07dc98e4acf807e0dd41bb89c6958b0e9c01f837716bd250e5788ac5160d248652093b912c9246e4e38af727722c92466cc9928251fa67d882d103fe286a388cbf717562fc45ff891b17b917067e38fc4868747549ec42d1932a3ec44ff42b583fe170209fc9951286291a06cc03f06ea0ddc1d3813f01b20ad44e78b6d18160e84597860118021fa435b42b5875e0e9c01f837701b20e841ba8343075a362457388cd056a1c443f7877307e20c0416848cd96d62ba432286d0856b2bec15a8a5f07763a6a1a1c601027d036609f83a7007e0ddc1ba83a101b2273c5b68aff18162cbc1a187e983ee0ebc511476f8ba2092480a434387e61adc3b586410eb634a495f40d9874e0e841f1813f0c2a180463985d1124200fc14c8289052a0ddc6c480d916de001c1d68a6481b30e9c01f8377074204fc300829506ea0ebc1a14007860239bc1f88ff51a56412c3b780d908ee1b7c0038d6286870d0c6c483e3075a0b441808c6285a3297c4ec864705a10d0e6c4899516ca2b6438887e90eae0d0a168c2d1130a233451d42d187760b4447787eb03ee1b7c6b18964919b07dc9b6413f827e0e9c01f837707420eb446645398a72358a466cbfb17fe2b3c5928a5b16be23343f7413f8c1604fa574cb6b15b2291c1fc8b0c95cf29945988c0b16de2c047fc820695bb07dc4ec4413882605940ad8cce882733cc0ae8ec4806300c40d6841295af03cc11f4acd96de3a7c5a8442f885e4f0a09fc03f06ee04fc30f49219242477431b413f807e0a641d7813e942735ec0aa8c0c918f304c00e84d701c6504233ac5d7225d140e09c82048467231c4e7413f807e0a241488295074e0ddc1ba8a1317122efc19883ad1062152c29f853d0d2e1a4c1d694210aa24a3c1d08443027e19d40168249056e43b40639320827f06841f1912f106e) (ReplayFast.packedGroup 6 0x2e405d883b103e23844328935127a19cc71a40318742001c14c836101b20dd41bb83a7066200c40c2928f0406246c9558e25021616020c2c295030a2f4411580111812319c625830105a106161158185001f003c5af418585320a2414a82910c2a49bc863824f107a152c6178c6718aa31446138c150d2643ac00f839480630a641448295052200c4137859726fe171c7ce8b91030a3af2137c29905120a54148897d0a422f4478386571d2a2184904859d0b36440c0f98f9d17220f84339883916f24d3c80185ed04dd00c60189427283e165c94690f1062a10d42058901282d00c62d789c10c3e152c2a886970a7a14fc244843f006127062d7861524de178c80c844708ce00c429086570a7e044232bce25029a078487b4521833e077c0f590f6806320f40a581a1006209240168829125e24d449e86430cad00c60d0814b107a0a7487682b722821b245c88ad9196e16240188521148d00c641e842b098e30ac61a8c43184200c460844c7860219f45278a61098e2952003c3ad000d246e0a5820290c33c1c72d89ac89d713ac523476f98e61854907475984560f544e38c3115ed1c2621a8c728d970acc88f80c3018e19a495e86ca8d7b31cc30a876f241e392c20c8e6c8aef20ec40f88c3114623848a8890c89d727fc5a282d1183d01565238a4112ca28ec4ec915114a9003e48d8be4800f0a241ba837706c20e9c1d083af066e001c05680b725d220a441d88c31146089c3804007866e0ebc1d0829905120a54148836101b20dd41bb83a7000e13ac007860f15d9003e0078007002a0d841ba83a1074e03641d7837705220a541448299066e13ac0a5801700aa1b149be911f257e187c101843f251901560078007002a0d841ba83a1074e03641d7837705220a541448299066e13ac0a58017066219a415986bd0d2e14ec31e85771f1e02c405280551b3e509410146bd8d3a4a5c504400f874e0d841bb837501b20a4414a828905320e841d78337000e13ac00a80170d261a4435e86391aca0acc2cb80b3001e186c6c1400f800e0a4419b8299075e0e8400b8691074e0d841bb837501b20a54144801509d61af431c82b30166029402a86931aca165c0a5800f087e080a35ec6930caa1aec0c28581014a02c40cd44eb8032005c602870909d61b0c36292ed223e18ea275c7090cd2029c34b85d11c8e04fc00b82b30c8200540d0801909d61af48fe83e10162029402a843f228a080a35ec657107a1af2384c0190d223a4c0538b270c7233bc36440a78032005c3348667056612dc31e400787420d8406c8377000e029c3078aed15cd029e0038337014e4a3c1b0837501b20e841d383af027e0cdc14c837710c2080e1158202814f001c1d0836101b20e9c05386c30d8a07c41f080c705ea18e431d85dd096d029e1b080d9000e0dd4053813fa2da2702053c36101b2199c334864107420ebc0038233014e0cdc198829905120a54148837506ee0e9c73a813f0cae0f84384869d214e18f2384ca3323a9195e8078add107108ce0cf81e903d61b1a09fc36101b219a4320837707420cdc1d7829905120a541ba83a7053a0acc01381a1027e32dc1f081e314b62d7c3848a23175a08cc4e7809103ee361a09fc3a106c2036433482b3004e0ebc0d0829d0c820cdc14c8289052a0a441ba8377074e185432b91fd07c2078c7c5824f149604fc3848c088caf20e40f98ad91646259452694391cb5001e1d780a7066e0e8414c8289052a0a441b080d906ea0ddc1d386930d22195c30a861b000e061431c8d651c4a1d626b2d3390b011d662cb822b0a96080e4d680111cb5061634986bb0b0215fc0c292ab083e1d62003c691000e18e431b820319df447c17a83e100564812101c6910c6e1a4c36482030d7b153c5df40078d22190433386bd19de18f420f84b70052052c0d08759201e20e40038a4113b2061c52a4657875e029c1d08377001e183c32b8aed95da2efa32bc36101b2183c1bb83a70cae2bbc5df400f86c203643488693066e0ebc1d0829905120a54148837721e231cc668854b001d1d6632080090d7a403c3ac8add95ba001e6068d7b04660564003898d076e26123accd6514821d6451d4d659af64db41194cef853a190433486bd0566009c0a581a1196f20e40f98ad91646291c56ecadd12c92c8e384852095b3288c9a18d788a4314845a247098602358c26a87cf131a1c244c248399072291c5208a3b13b249dc52a483990722eb49b68b44907314849b68a2317be08cc6c28b2e8a4327fc56c8b0d16a202446b244d5996e393c67781551d810d8e1b18520813f22ec0248e1f013e135405a88388a8b1a9c34e8545160238e48b2802c91d709841b092830d4e1c141d785e311d523ce74a8ed711e6252a01dc0510d3a040c591827717e209242a2823f007603cc93c4bd584c20d849418c7300a218541d783a11c56049c08c8e4b17aa4052715c31f04c20d849418c730c2a1744a1586a700a2183c50283af074e492c6958435278638ac05a807920c12e1e33386690c1e1854502920721ae3a6c0588073029e2e1a74dc01d01922e0429b4b87970e06026b2c187260506b621a93c2801f0dd406c83a72236052c0d689a110c2003c74a86bb040618da007c7e5001d268634d8695208a10646d384b7040603147c741ad9e0e14bc1158e5b133e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c00383a704c20cf434d869906420c8c2f48a091236011c6f44055806201c41d389008063001c87e80550d4e01c41d68007063e27e401881530022203462f415380e201541d6824102a60e9c3538007063e00c408f812d0ff209dc81793c321ba24ac3f284290ba60be2199c6a706b2465436342f9938e2d7c567854c848324d441d88c310ca23f445c890c82a7001c02a831f00e2029e941826104810156053803100e2001c87e83a702a60eb40898725115a015444a89c682a70e9c089860f05f20eb432b8725112a0152053c03100e2001c05390fd074e0eb445686e3137a0be2053c007074e00c403880a70c26186430e869f286e2674297834302a6094c149800d226622141998ac682a71a7c30c83ad074e0cf419081251136001414d943f24663a62053c007075a0e9c11588ad1242029c4e388e3159e22c40488bbd127636d2018c03101fb001c87e407582621fc2018c031177e00c4038800721fa03f41d689c70c36267403a8153063e1a9c71183dd226a344450e87d904ee0c7c1458725074e1c040648227105e20ec432898511f91c06056852d27861f94006415380ea044c01883a7000e43f40a94075806203f430d800700e201d418f928304830a14711407580ea00c400390fd0aa2001c14989c72266052c65c40fd875a01c4018800721fa0e9c07e812d066a249c1208e2304ee2ba2120d0fd0226054e41c89c681fb00c40388007074e054c18f92830d4e44d4129825f22461aac04580fc82a700c44e38007074e054c2a8874b142232e20a9c831133904461d3833d11360c84120861e80630eb40388031000e04447cf87250572054c18f86a7226a1f641ad8615040709843098f07050e371c5294153826212f430991d3135904463098261067a4a0c34a8b97218e26b2018c3ad0c1e09843098071000e0e9c018831f25061a9c89a811f13f2431c3fc8277197a03f6056822701f900c60388007014e474c1d386130c2a1c941308b4d1d2a166c088806d0b9a3acc01841118b36044c2bb872517224b340a98030814f098403ac007177901c603a8335022201d4191831f02960c8434d8007074e0eb49ca80a71b4e282404584b5005a1c0487e861f00e2080a380c3a70c2631cc023891a814f001c0888701000e0eb403a83210d2a1b2c40187fb272a044418f8699074e18e41a180a71fee2efc30e8078900731cca048419240d1fee00381110e0201d418f8007075a044434c83a7134235dc384411180ea0c8463c811088a348cc8964343816202d441a411180ea0cd403a83210d321a5434d8007075a1b2c19990450c72226c333930080eb001c87e8075000e2efc130861518e6492c19e407580ea001c1d683a720560444392811f025a0d0c585869f113e08ac275892110c2238c4e088b0822301d429d8eff000e0cf4228928c80eb044403a81310ede001c384d0fd177d01d60888007075a047c096870900ea1a9c1ee8b0b0ff22b9c0118089015a02dc81789270c3a0a2c4ce88851ca901d600390fd02220cec088811f025a0e9c089857723aa001c1d680750caa4adc68b863680eb0e9c08881130aee0eb402a87090e4a1fec08f812d23aa0eb44018bd30d3a00ac67892211012451431b82af0b3a482c200861f21ca01d424a480991da501c31e48038d26047c09691d50c3e23e42a4802b091a3a4c2e2470982220eb43928113074e184c30a85d10c1e1c246398bd500aa50ac7498e950ff708ac275889510c10446003833d04c204443fd8365177d1fee0038111067a097c12982850ff2008463d4111800e0cf40888701a1fa06161308bbe8223001c19e82850526097c1308253074e0eb40c2822b13661a7c6f98233203a044441488030ff61c044044111867a097c12983ad285204445e949b3874e003a0c2c18509122b9c87e861e830b154424692eb015a252a07ec0ad01720c740c240f781fa03dc60c49ad936626b24decae516324ee45db49b397662f348f08ba1093a30da4d3d1011c510be64e789a7139626cc4de89cd0b16332a092c27f05f204924e8c8611329248651d892114ad225644a822b11c627065678c1e930b07dc0488d87193e05746df493da1ba508c7414901a6de165c67693d51e6615fc9ab81b691c727bc4fb93b9143522c65d38b1527722b82456ca4713fe2d145868b5120462daa0a9c59b17224b34889815290c325944d389551f6626f2275c22b09d520e650f8b5f15ee2f748a88b24903f301c5d68a6314462f7c8118b2e8cbf00b405c882905c1001e19b80068caf2dac5a282d116ae2df45a8454d97562f745fb8b7d17c9102e2ce83e082a733b439281132482054c799805482a72e4415b8eb88063273c4b28995134e255418080911841001e1d680310c1e0ddc5df83af0062186c307829906ea0ddc1b083a7000e08ac12789c71cb6052c08591330a99001e018861b0c1e0e84003836101b2054c2cb928d1a1e0c520a9c33105220e8400383770062183c1ba89c706c2036430d8299052a0e9c244813f143a14842058d11133a195c2ce81530546274472d4153933a1a3c0a9865f110a20f4458465791c61722290d0ed22821b12205c1f31f3a2e4415b840b201d1226349854a887f287c0fb840b97ba287c592927715ed00c61d683af00610e561f082e084df26344e78965130a265445689cc830b) (ReplayFast.packedGroup 6 0x54e0888007229618541308131024604640a985e9232249c20a9d3c71e1604fe58c8bc717662de422e8a15187904c60038261250e4a4434d86950d320c841918433088a511432f4111826209845df813100aa044418f86a7000e098457d8653023e31f2098c131177e044402a8007124e2dba098c3a7000e18543828131045606b2098c11100aa0c7c353800702a64a0c38281311602441434e88eb013d044609f83a7001e04fc5df813f000e044412f861f04624a72088c13f00aa001c088812d0c3e08c621b87d30e2d054e130870518e617445028433088a50140a9833c835b3c1c5cd41538d323fc422285e8827f001c30a82610e0a3c1c6378055875a0a4402a8bbf000e01541d3837506c2054c19b854b251e1a4c09f875915de0b520a9c00702a60cdc94e41538c3e015630780070c2a0dd43828f07074e01545a5401f810e021405680b71076089c00f40afa6fe165c9b786932586077c2c04055852a2f44529830118cd001e1d78006807f48ec339403185063174607847718b1001e1d080550c3a06b40578007006200fc18f844b0462054c4be8054846301544be8031089606b434980af00aa0e9c581842f283e10a462288710ed2030c28140af88960cec2258007006200fc18f83ad035a03f41188055074e318c13d84eb06b2131c07f831f0e6e1a741b180ae89d70eb413d83a710e2131e34b84ea8463112c19d844b000e00c40d680fd007e0eb4349873709661a4402a83a7098e13ac1aa924901fe08c42c0829b232a07bc2d5861b227a14aa275c61b00d1131e348869313aa21c2225c007006200fc9418261035a2efc815842281fb00fc29d902b024e3bfc08f8ea71a5501560038031007e22dc01881ad000e00fc02a844b01fa2efa1bcc23106a903f68de831f04c24a1c08c837901fa48aa225cb030359080e5e3845d16f1015602a8bbf00aa00c40d68007007e0eb418f826117aa0cf43928f9f24960ae42f492430d220404101907480ab06b402a8acb085f04b408f81ad000e00c401f83ad04c22f549f1843506f101560d6853b000e00c401f928300aa153c13087dc87eb20346304389863e4a0c129826104be1aaa0d6c007006200fc45b81ac80eb3e7c03a41ad874e00c41c483f50c1e00c40d683891802441c5e641ad874e00c41c481ad04c20fd21b2cbc10b8906b61c48031035a183c21741ad800e00c401f8365025a049c08f8389075a090418f83a7035a187c66492ea835b0e9c01f812d024e047c1d682410e4a0c7c30a92710bd206b4479827704922f5c2d1822b049e13ac62b914120690d960038031007e0d940038031007e0e249418261085f0e9c1fac4290e210e260038031007e0d940038031007e0eb41c48bd5177d0e261c4861b000e00c401f83f5024e04b408f83a7194647541c4842f04a64baa217c127023e001c01f83ad17aa0c7c1d3842e87eb001c018803f07874a0c129825f13bd0e260038031007e0e9c18f8055023e049c0968ca323aa0e243a7869d04ee3eaa1c4c007006200fc1d68bd50712015409683a7024e047c65191d50d260fd41e1854888531cb45ff43f58e4e15221c4c03100aa04b41d38007007e049c08f8ca323aa0eb45ea803f063e0eb4034874f0d46187a034c27704f64c5202ac007007e0eb45ea928304a6097c4118bb5133500c600390fd075a00c402a81270dc601a40188055024e0464091838912fa1a9c18f8bbf245609841bc85e9048249c21c4c3a700d200c402a812705f10de692185e9010e49c217ccae5179a2f1c5a58b19101a2f4432183b7071103f634986910bd21cdc7258de880d30eb407e803100aa01a45ea8127177d01a60188055024e25f401880550232049c0918bbf04c21744639876f1c96106c51e94450d2a1af202ac031000e01a418f928700aa2c0c384405580620154034831f0d4e46f4003928304a60be4943870885f34a1c00383ad06f209043554069800e43f4034428390d62fda034c03100aa01a41418b03177d0a0e13092870d361a5434c83230bd2282420c84b9263e029e27f86c280d30eb402a80690c32183c5d58bf7164a287c5ee902314b501a600382830e120a0c1d68055074e00c40a8861304c21854943881f0d2a1a64191810d0a4217a4215883d16f20be48698e2f0a5e029c7f78ea91f82384c81c8f81007a033c161806885f322b440f8241170245140a7858911ae07cc5e691070c86131c5948a5f05420fd2141c055075a00c41bc82410c4d015600383ad00aa1a9c01889392506094c8de831f21c20a0c4818bd280ab001c87e8054814f08b44d3405580aa029c5df423f875a4e543ed833c814f015400383ad00620e9c13086150ba2183c63992871c96446c34d8695245e08fc859829701de213a02ad28f000e00c40c18055075a029c9ca803106f2015430f40a7875a0cf4129825f014e1b2c9aa86970bba11342a740a78d261a442a791331bd201c631e86370cd24b1a02acc73140a112c9434031800e43f4018807100aa4fdc18f86a7014e054c00883a7075a1c9417c822b09d62b3c6254153a7c624ac9ee40a780e2015418f8007014d015600390fd02a601542148011074e0eb4115872505f213ac49088e311622b3c987442982a600c4038853b27c6047c09693dd005637a42a442f9845627420a9c00721fa0e9c0188055251e)) (q (ReplayFast.packedGroup 6 0x3f40078007024e182c941860504a62c3c41b8e39048102be00f83af001e004409383ad074e001c07e891f0222021c04280ad017220a441d88e11e5202ba088c00f002203f40c18127022200ec5c483ad074e001c48f81191cfa207c29790d318d904660088127001e50a407e818300760eb400386a5074e0cf434e825f02820d0c1198801146644cc7c785a509ee4faa088c3ad140e001a008c0fd001e001c1d3807501b2168c5eb831f0d5209f45c9835720ea068c0f69351005203fc085810907ce49d42eb80c705fa2cac21180110c462f3203ac0070f8e001c0078075063e09f43fc8021023e108a07ec01f001e044418f800704fa2e4c354835703da0ebc92480fd160608143ec81c881fb001c30080fd02220ebc1d380070d520c7c007827d06ae2e4c0f683b50c020eb43a790750fb21a5c2ed85d722e2008400a854f127a304c091900d231a0f9c463822705fa148c592811913fe2d440c38acc82471aa413e8357172607b41ee866b0c0a489c01280e5179217c45af811994b62fec50f8bf71c6a271a088c0070c022efc003860100ea03f64938626815f0c746984075800e03643528b970c020eb44f6852100e9027e00381410d4a4f6c34e8253276901d614189c7286a30ca02ac66110964dcc73482a90815007e01d8bbe801f0ebc19883a706c2007c1ba803b001d007e00386050522001c1b080d9273600ec5df836101b2001c352823300aa0eb44f6852100760dd45cb83a70c162e2400f80750aa215240ed8697285901d6003844300ea047c0c640758a964acca1690dc803f34f400f857680ab0e9c003836106ea036401d83ad0cd61a942fc80550b2e3ccc8fd8f9080ab09bc21f88ac807718040034031816614da003c031116e001a018c00706ee43f406c40258f42135a003c3a1075e001c3718024803311744cf400780760cec0188025000e01543bf801901b2001c12c802506c2249c56f40558032036401d803106c20a14003825304b227ec2f0831f09121d3a01dc031003203641d68025000e186c18f8361067e0e9c941811f025a049c09886910076015403a827b06a6027c56a902b2785027e30d93c7013e46842918e1f0456093c690409f9f8e19e4343801d018a3a5a03ac29b1c820c6c64d801d1bd2136a02ac27719b900ee093812d169a41b2018c01901b20eb401280070c360c7c1b083a70062047c096812701fa328c6ff91d504a609dc124829d137600ec694868d06ca08ac12785a317ae1fa47e1403b8d0e18cc3448df68063006406c83610785009601d818500762efc00c80d9007600940188c0100ae0eb418f8361074e015415c83f480ab09dc2ea8c5704920a6c8a083788077001c12c8025023e00c466080190062300402b8007007610942d18bd7192d00ee00382590c3d00c600c802500622efc00c80250062001c06c831f06c20eb41d382610c2a31cc2e88cd1140a10cc01d8693202e4f1c09f4031800e03641b083ad074e049c08f812d194618946ff82530e0a090a012c025003203641b081852505009600c80d906c24a0c130800715f6194a00cc3ad0062015400c831f07ba1a9c0038111015e04c403a8ad5243a0cec0a9809f0232048c0d6802516d200b413b8bf0813f1a9c4f5801500a2012419984db09b20f7c293915e80eb015408880190d4e00c400380af02620c7c4fc815300ea0464091833b013d06b63538a48813f1a9c18f80250c36483404f802d125638cc7cc409f805609dc04f824882a7183c0884131863e001c093811f067641d4382827716d902be18f83dd0d4e19547298e8107be04c49f48d0323421f641ad403180aa006418f86a7000e0444941860f04a6097c05780308263195472993e9275d02be7488ad516ee178401293488063006402a928304be094c088860f0d4e0c7c0038233015e00c430d920d133a2874a1e8e1f117624ac26c40318c1e1a9c18f83a70c36267450e80310712021441d892f1e523aba057c655026100c63079283000e148c72b8655275d006600c86e3022100660578127251e001c02a80af024e194c2218019074e00c470f8423010e20a4451883b1186238479493608063015408880af024e054c0038031010a02ec89b4031815e001c8a580550222049c0a9861b13f6119c4ce8e7d067a448c9d7865d226e1b3c0184153800e196432a8253026314649d74019815e001c08880550c36148c9cf92ff0c1e189c29180190b8a0cd42ce859b16d21a3c32a86bb1cfe3e6200cc523074e08fc09886cd1aaa1b3c0a9802900322f242584153a21612fc5c580c70cba3af2098d2ff0c1e189c29181310052106426b86cf24be12c2098c44f1806097c88584bf19b20cf2057c3a70222183c0078111074e02bc00383a70a460b544a5865506363f12088c3ad022204c48de8055000e054c56a8ac5035a049c5df8127023246f4353831f000e0e9c1308615087249c42f4803b13f215120d6c1110262054c0038ad50d4e0c7c02a9287035a240c9418253063e4a1c8de800726923a9c17b9124835b4a0c12986a7063e001c5b28b7682a704c4353811102a64f1c0938bbf063e185450e813e82a704c418f8111250e2efc02a928304a6044418f9287237a249c587413182622efc098811115fe001a098c111074e01540038261229604c408c815305f217442578b8711ed) (ReplayFast.packedGroup 6 0xf143908fa9019e035c2f586a904fa0e2480080db057a0c4482382dd04e1036e1b383ed067e0acc81282390e661d3420e8d5281af093c3908fa9262637d41f6861f06320ea4129908f03a2035c15b820e81af411c2d4908100be13b4145829320023f7416e86fe80b70d9c12793131bea0c1430f867b0632411c20680d121fe036c02d8efa80670dac12783671a7e0164019861f0cf60c641cf904701ae036c1e683cf02723ea41d4825303ba0adc2258123041f3f3c27541dda11e16a40ee8321090e04cc22493ed0f6e26620eec80510ce083c3db806d27d244cc0a44139849e44548e2822908d203c410783211539036e82383ed067e41ac20682df16f644548e2830908d2423c3a48751210207743b184e909da0bac84392dd21224094319867880670d9c19f86a904fa242c1c48305079a0f3c0199025223e45c415d83110e9e042433a869b072e40a431980db0bea42b42c3820e80670c141e7836704fa40044858d3f07da0cfc89f873322aa1d3437283731f5200cc74783290fb204e40978d8d009234821b9d1a90452038c823841d1be90c161b3827d20021aa41c4890b0bd60fb419f906b23ca0c141b984fb062244e439a8f63078240922eac079000a4f5a1c3ce851ce638fc1c3873c84af095c35e8548807f00fc49f42578baa095c2f446bd8d2e099486e46ab922a4c4234cd4030d391a3627e85c88d134f2c86e84350a9119b628385891e1100461118231079a004232fc0c90a3a1f242e4465d887a15222a6c5d10a9a35da32cc2930bd11086904841f08ce10842bf4657825e1f6401386268ca70e7c3008613047e11043298e211802015c15c8fff18c1194e2208e21073e08fc2e893150c4e030c3ec85508c4f01a49fc93148c47174468d461b97961eec5e1404b80962f222d0c4970ad9046e13986a7073e0eac2d040bd8ba2110408d8e2104c6437400180bd216116862d0825f0be30cec97e93ff0e290b0e161901a8bc3174447b45dd8b1e176e2dc929f102909869f782608b4b29dc0ff89708b4314ec2e893d9067a4bcc7db457789664f7a2a6ce4b262915163238bf88a57148c89b440b8d52102a293c09b01e914663209322882f245420b44a9a2d218f2096c0b5095204b49ef44c785c60f442638cab00e9121e257927b0b061a4c34b869b09f6121c1ac4515821244940a44273914e4f141e882e3220209cc2d24503922a27ea275ca5712ca07e44ec44c78b42229a18ac379062909ce7288272896302d42548517003912b621c931703221892253c6970d361d3a0f6c4fb03da10ca218c33b1f2e110c094855086530ca407f84308913443485784d8889f14446ba434d8d4e0d320c0c14504220602225d3e908963f1c5c6444ba7d203243e5801c887f40ec5f38be9173110e693d88f71c7a4c5c72e81eb080110ce29d8dee847f0b8c1e893c5226a4ea4716823f019110c613e8b92885f0f449e2913523624dc2212c04f04d1108e25493de88172e4c07f907487eb12bc88e85151ce21a5c98b927b03d648da1eec7fd15550f5e10992de860b09f4354840d23ca3cfc68f427184e20c1205ec431017a12b480543c3a316129c064434d87ae0d321d0c08925c50e26013832704ee41d2023c047089d0de65838636814f39dc0534377817a18e4158802c86eb0a741c74343809e47b4097432b86560d0a137c69704dd0db6353866104fa182c33a43638bae3eba02ad26900a908fe1e886a7114e0d8417183670cd209ec11f93bc86c30d9c13e91e51e7e46521adc37b0446461449884f7102601de03b80ed0a650d5e2a586f90a9244cc09743438bbe456a19ec53b1dfd0cc600a833080170d0400542e989fe0ba219dc53d26d10cde86c8fa8866b01246854333807a1b62198c0b728190cbe1f689b883a7074c6bf4323818e4cf2179c28505e5002e173800a86434efc947431f893a2aaa18ec83d05463e7439280a5251a504218dc9a3023e283217cc32f12550bde6f493fc85ab059c8ca85c6855b055476442a99e3a1732137d2210c6d098634b8b530a9d097ea09928f253210649f1424386d2090a12cc287131d094e2d592370a0a1a3a124c931230a504c8d34243843e0a6a120cf3f232a0d5211fc3670d221a641e883dd05c108c61118d80843f0da4206816d1151083e2d1908f2102422469f8477100907b60f7820483b712342e241ad8b8e10340f885ac831b24549f141858446235a0c1c4f927e1054e107821f01b1050625788f7055a39c428280c5247d04fe560845d05c904c625788f71ce22f3c096c4f9003904ae1628e0a824702947e393aa823f15846a74119962a127458e41118f42009492c85cc81fb198495f40d9940a01d2057cf9d0546173204fc4f909ee1b2203ac6690cce032201dc52f2111007e1e9866c802343942e6400fa6de21249bf40078742001c3048007074e003c07e8011003e036418f86a904fa2e4c1ab81ed26a20f9c06382fd00762c141b6403b863e2e4c354835703da052427d85431bdd007e01d80750022007c003853b20560db201dc01f075e0eb4008928f002214ec00386a5015e3f6c815803b023e04b4095809f1fe22b543058c98815f004457880068023003c00383a7002202bc06c831f0d5209f45c98b41028a4d441f3836d018e0bf458240af800e18045df8011015e46f41d7831f075a))) (q (q (ReplayFast.packedGroup 6 0x46c467940dd8ad20abc338867700660de418a84dd1c5e392c84090891f52421c84784c101ba16d420a81d1093e1c8c1044143940a00441b382e304e6054c263401986ce0044309860f0c0233442e8839f0c4e01a498a8143028a0f34191913d25b6090c19c8ef3043e066c96a8def003100460038011000628141d482310c32249a118c39f04620f341e880bb0116022490a93de8023001c870888904460ea411883cf079a0f441b3839f002209642e693df09f20324039852d179e12642fb434b851e1532008c2230b9a0e241188351079e09640088367069624ac0a1834f0756001c87083cd1c2e13cc3d08077096e0a6c72393d9051a39321c4c231079e0964111836707560ea41e683d1071223648af43898b9213f42d680c9095e01cc07a872502f109661fd823186ce0e7c9d483a9072e088c1188319061a09642178389028a46c41e093df22be1a321e0cb090a0a172212cc0890116096431e439786ce001c00180890042022c05b814909510e261b3839f115245a48f28068870f2f5c21f908a86e704a486e43618b121db442285c686b34a9c88b435387f20ef4368434d915e1ca424084751a0d0cbe6b68ea082af11d465f815719a50ca6675847519cd0c960e083b2863b2e7459f83b916210c3e6c783411b950c26196839c860b08e482b42eb971e2e743268b9485bf017c04184e70df90b6e1d282b685a334ec6a0856b19c500662a88e2f003103367fd8d3520ca37b4066906e84d30e948914141847a001c1344131828204c2147d20706464b1a141c43d1aed09ee9d9846284e3001c53642638a3e5062129c0b301620f82120d05f0473416477885531dd908de0f181e50dd908a67a48bcf0f1219da0b0ce5b1afa08a45648161198d08a66be8cb11969083e4df897f07762642101d34d1dd507b6209921e83bb3c048b741cd9a8e11d46a441cb9cf2349c0aa8ee682c7058c240815d1c610636693903708e640ca0c1cfb91f7a11cc67e4123a41211a410593f282373d4c65d816302ae333a085c0152575035e5689144812711a423380b515f1016e06491b703c6397a01dc41708cd00663db88f4801b00ec001810b0d4e0e24006836d0c12093c00c834d0d4e0a041d8818c803308ac1ea8fa8801b042c3538389133a00ec1a6800301ae003487e824f0c3e400433d805d0272420400c93131636010c889807901d637d48448fa9208e4b9c270805b0502109c81240198c3e50041d88092801b1a9c00c8123286e013c02180510536003434580a281af042c353803b21fa093c06b81392102152c101410b8076000c08586a90c120e241278e4301ae046c194840b064a2efc37c81830a910636141902482371824127811a821700ec001810b266a093c30f80191c86035c21083a52102080c19f86f903da0d54438900d01860c3c03c822f2051060e0f682f70ed20d52091c915025e3edc9c9410ba66a093c721810b08424202049c24f0d4e04e4840899d0cf634fc09181a5074a0acc81287b708ee4bd49f390891fba0afc16d8fe3006a024c6fa4139a4124b243614123849e08ac00c8fa927da22ca00cc24f0032245423390808237390c9478a9c807700ec30c8aae82174a3c1014019849e08ac7d482d1159e006419740638c6a0b5a01dc27d266a187a019c4f90ced000e01986150066183c0198613153a0d9c01986010216035c09c803b073e184c00193130baa0ea41d580b3016a08940768bcf2822172432989e500c6072c0c640638a9e018c2f1857b1ce2048a01dc61306ce093c300860f023600ea09cc6a707a20904453411b9c8626dc2e8843880070d9c019810b0236184c1d4839f047e180430783ab0ca627940c1825504c60a3c2f285e707ae000c32b813883070d9c300860f07560c7430980d7073e0a6c18681830272072e2e8931525e616420c1c3fb08120d5427d806282170a2c0198615021633941d5803302160d9c08d83a9073e115c309823f04fa09ec3078287050a0f5c0c184470bc6195c6e78122830735dc09cc05702473004638411b8c260d9c12785f10c1e00ee21f803a821700cc30a80330216184c54e410b850e0d9c019810b07520e7c22b827d047e09ec30983ed0c1e0a1431180571802350c8248fdf046e409a085c61306ce093c9478e4306ce046a019c03301b7187455740d78d26129a067c1490216059c2a5403386ce00cc35383d1114e0904143836700661a9c1cf83a907a2229c120845704f60d849e28469071226741d5823f07da103488081e524a249643908de3001a236c067835922ee218c0178051070e035c9478a2881af0cfc60689111daa284c3f09308819f13ec0678149227644ca019c0d701b600cc09183cd13e6173206bc0db01ae048c1e7836b07f60d9c1d486a9071209f41d5829b04d2104400a804f02924a8c80e806312a9035e06d803306d6048c1e783cd01ae187c893865e82470ff406dc03306d60d9c06d840d06320c342e685c7236607bc8f2861e81b700cc1b3821301b600cc10993a906ce048c03c801502920a2c1aa41238066084c1b580d706ce0ea49d4812306aa0a6c0a48027002a09a2091c27b0192060c30f851d1719036e354827d2816479206bc3190c3d033e1a9851480670eac019405b839a072c77d84fb1ec500ce1b5824f06ce0fb419f8033262637d402d83cd079e) (ReplayFast.packedGroup 6 0x9542fe8b3a87f30e9c54685fd15110cbe3ce918f0f7e0c6c11883b9034a163c19784c7023e07e41fc87a921c61ad432084ab074e129454244ab966e178459e432f870a1ac42d7832f04aa438456042318b1e1ac48bf87e70fda1efc11887b1095633e49228511065e001c539432f8cf60e9c5468a8507520cbc2fe8a2715563c9454444aba2fe1fbc3b987e70462157c79a84ab074e2a0c2209299150912ae59b92f716690c6e25e84b909560c6c5d444ab834a12ac30484b8897b12e40d284bd0bfa12aa25ec61109732eac25e831b097112f633d85af16e610fc2af924507722d141d38a94897317fc10f431b9cca1f9c3ce918f06362e945d5926717410c6e73287e70fda1ec43ce918f097206943088ba306362c0c54744b98c222e7a255c4ab09722dc4323925b16660e9c54044b98a22113c2af924507722d0c1d38a908957283c2278a02842f0f8c10b84c68933493426240d1a4a6037c0688cac88b7009c01093d102150cbe2e885fd065d1116222898a88a34a3c29d845116611116309898c8707001c1c143f3a17a1564789408f811e07ec0d843d9820a15421e2c8cd11e50f0696581dc86b30a441a6434f895e0e5c93d416980a224540978169189d04465c88ced0a4607942d692cd1296044425785c0866313d48984257887a095a17bc0c505ed0c2e007830a860f33842f842fd804e0cc216ac6631b7109261d58248809301243e940ff81fe0b5217dce7b09790bde0638bf285e3175c312428d87e61d4c911425597062e745888a0b167e07f41ac4199800e2a1a0a2c6470289065e5538613154905161dd8ee281fb1984352830701f90036309836f0c3a0032053d21325f501d65908613163d019622e8563028900a64a8894912ae23bc4a9400fa7364dbc6d885970052003c10d81b5260a160c34982fd014e0f02007c029001e00a400385970dd60d3c6d8819726fe1a4c2bf93051b1a17140b5817322ba0f64364819900ea01948eb828d053500a68c080290097001c62340298096165c01486ed039f001c55740298b2e05ac6d88597005242b42e2402983c60f149be8693260a4aa40e780c707b2116c9be8693260a165c2bf8691127e012c10c81b70052171431c84b90a3e187a0e7d37d0d2636c445f80c8833303bc2cb86c70d921a4c178857f09fe0662025c3c50b2e012c2c1857f03be1a4c36383931f1d012e1e2859700964df43648693260a4aa495f81cf04aa0e4c75e42558432001c06383d9036e00a424c84b8839f165c02583c50d924df4349930503c6073c074845a839f0f142cb804b0d92078c9be8693260a24fc003838325524afc10f92ab0c1e4e7c8ae92c319720f641d88965132a26344e687a7139d012e27f804b0332165c0b541999b62165c3878989178a4c12025c4ff05fa19a4349930500960ec41d181b700520abc25c404b89fe0bf434993050b2e19a4348869505f6183c004804b0b8a183c30a91be8097001c1e28db10b2e12ac0dc83b30332012c12a81cf27f617a2025c04b24be17a212acdb10b2e136c22282f704aa37221e2c5970b8a13ac2cb936f043a0e7c109923f1b6247e43648225019219a43638693260a06dc01484b9002a490417880650dda229c11183c51132147c2898f0700f238da275c597073e031427591e909e64e82275c0c50b2e0e7c10e923f09fe0ff436444e98c8a0822273c60b043d13867338e62898f001c24344a9878e313a24cc2af0765121e4b8861312ed0f5e4bb83d712f212a44b3849912ea121c4b785111ba21772243c97112d625dc2548967093225d44bc87ff090e17c42868968895318744bb432f865e04c2253c61312e112962f08aaa893318644bb44878c22121c2fe8972890f121c38a853b12da4d02243c67b268216244b6917b0a7622fa228c1bb262d112e2e18e28855b057c15644479b8236ec2ac8d868867001c54644279f7e0fbc85042eb85d62e7459f86b71621108e835906508f234d2210c5d30bd110761128213003e19ac0644413a3a61046735854e8817001c53543f98ac2163c2dd43eda842365207ec661003e4dcc35285cf01fa469437d8457053e4b1c912943287af18244b943cf9a26350a1e6c007152d0f168908e251cd616021e0c20d05fb165c9be82fd0d8d0e5e9e685a2871318cc87643878ad212fa1a8c56904cd0d3e0218171000e04ba0b4c5e3020504ce0b490ee820b04cc09781050a910d2e34f893f24321b12197c4af11ee0de4738858309f248a2193cb1708a10c8e3518a92845f08dc1174315894a4fcc89b42af8c26097497e825884e74ad420092bc84b3001c54e4243865e330a118c1871fd5087e0038ab4839b13341338d510e4e112489987b3251d037640b80dd039907760ee935a842f2b0408d42098b1e1f7c1ed41d1800e2aaa0a2c33f02a204f40498f0f053247448ec8d5b1f7a057c750409388da024c7858467041600a40a58cd68287005c2c840dd890211e484d40bd9a32400a034c5690b4500661d48615140a001c00186130ba228140088367073e0fb43078601028601a400c89fd004e095419391671c420abc0a280dd042e066c05e84b3026210cc1a540bd940a02f206ec32722ce0abc71085d119a2054450280dd017b07440198209017a38bc72142098b460e1a0e8c5a324fa108c133838681bb0abc06e8576828b)) (q (ReplayFast.packedGroup 6 0xea45c88ced04560e8c2e180f111324b0413392c3236e0b5c2a481e3052e0c4c1438115050100a61d483b104560e8c1d689b504b60a44010889904ce0f62010c2a71711006e00d83b1075208ac010854b0a7a14fc014894b015a2802014c3a90456170c96180b714010086014801b22d60ec41d48b9119da08ac1d68167009e0f6402185c321de159c96181e301420ec41d492c3075a013c097802107b20e8c12e91330a56019c99b91350501019e1d8825d07524b0c1d191af019a182445b806705220bc2066c291050a0d5414040a187620eb402781db07b1010e1d683b10036013c1ec83a919da00a448a84bf022645ac0f984d700860e8c1d6861d265e2a8c1188a7080870eb41d88915097e135c12e8c4e8053006c8b583b107522e44676822b074607cca0f8899251e26d40b383b125320e8c12f941f0a760ea40078871052212241d183a900524cd430482850cf20bc2014c44109120e8c1d48119054e0d5413e82ea80370ec41d48b9119da08ac1d183ad003600a481582050b324b3492c82d7251e0aec0138d8c8053010c01480a107620ea45c8822b07460eb44a583d901de005c8dd4043805202841d883a9172208ac1d183ad0b8603c41ec85510a924b0c00b80130086059ca17869303c60aec8a282d701b63fcc8d78249022a187419882951b12033206dc3a3057632ca014c0a107620e8c1d48ced1722006c11581f301b6170c96181e103c6076c12480290c1e20fc1898727237500a61d181db07620ea496180b70ace43bc1d68ff30a061104221827905024cdc30482f3052a1ab416b82bb25c2362c10b8255005225ec172845d1e1e356c0aa8ea08053046c135802884ab09541e042f387620ea496180b7266e46bc30483a305e3033456082e504aa486a066c42301990a0630f83831f22046213cc3551f6e0d7c1b7861e84ab25ec2b18ac084930e8c17941199712362421140db875a046421e80da82330ea41d8806b01420e8c6768b91003608ac92a831523e604641b2894b0d3e03bc16b82810c261c9a08cc3a3075a4cbc546811904922a8a08ccb2d02322c544c68563217a117410f90c90c0a14345974249830e092418f8a94849333a47bd84771ee508c60c381af0e362a54555912921cd05be87e836480d701ac11540a1876205bc07180a124ae15420b7c3b107522e44676925903ca08ac04e816f129a17120b7c3b1075a0f6200dc70f003603bc37940cf83c205bc06741fb875624c48c291a70492237c12f41f584421fda0e9c0071575049e8c2866d1261047e0038196811f0a446bb406b81d2252a02fccff08aa3b3a02cc059128a256c0fe895e80b3275c52289d2803b0074260850f024e192c32485af0b1e047c33d86b100b2168c328856900d607e40fd81f500be39142d58c7703d607bc1de8c3f03a630e202fc4fd0a023224640808300be1054370406b8d6216bc02c85a30ad20074260867b0ca2143c093864b0c92191c2c7811f034a16f462487ab0f5a1ea48e391c50e3a1e343c990e309fa14040a892650d722f8c6448c81077e017c20a84a30f0e1e2c3be870d0e061184047855f22ae156a02cc01d0982143c093864b0c92191c2d7858f023e19ec648852f08da016462685bd1df21eac27a84f30f3a3214646918f082a1dec39540598b5e14bc23681f903f607d402c84f509e632146468415010613ba02cc52f08da14d496b80ed01ce31a460b8c2900b201ac374865a824f163c3f1411f8cf61ac43108645023e19449c18c92823f325ca0d8c90821b001c54c401d8462073c304801d024e08c418d8255021a445c3f38279023d043612a8127003a08c418d810d04f34a6c0cc8bed0a22157c2744255824e08c45dc410d824e087c118858f04a900760938231063606942c7810d003a09e419782f104ab047c3f38be304a90bc633d86b10b5e12bc94d83f5026210ec34b82f124f60bf446783a916910cbe13c801d024e08c418d91170fce047c94d8bb884f30434303801d821a007430481270462163c08f87e717c6445c12acb5b06d62bca08fc12704621e748c78bd8803b043418d82310cf606941c286b10b5e12bc08f81310d2e49ec1a78e5d21f2141400e84d7059e18ea08fc4af0bae0b5435084390d3614ec7cc853713e209e2086c31b024e08c435885af043e175c197810d095e4c8c21c86410d261a6c29d8f991c5e141c104410d8b1e1ac42d785a304aa1eac3f3811f0d722f8c086432f824e139a086c3b5034a0e145ee89c708522bdc0c386a906d23d940d0810d0d3109563ce918f17b9049e118831b0cf606941c285eb0c8e399422787e70fda06643ce87b1231e047c12a8127177e2cc45ee4127870a0cbc5d889b1253a049c54f432f834a1ac42d784af253604c44d586970d2249ec98b839706fe397437385050ed228fc7da8b4684ab113c73287e70c8e1e748c787bf046206642f5831b0cf606941c2858f0d6216bc02b82551e4a30b464b85a315aa482c643845f0d7e1e1c3bb842d18fe10dc54c83ad14a109565dd929b17b508c630a831b04620ee433d858f04aa1444227855f09d208242dc86410f561e748c7832f074e0fe455585e10bfa2a821fccaab0bc22a8a197c641065e2d442f08b6a865f190419785fd101d0cbe2f085fd169d095618d8231077206941c286b10b5e0cbc3f38e6507f2) (q (ReplayFast.packedGroup 6 0x22f4484912b251500261d88008820f374c70d85ed1c19038e40e888107c9002606d8007001101060df8e068013044407186070c2e045408c85c7001206ec0f5804109260492020c10723e900262e383a50c0e00240e280412526005409281ef23e904960bd811b82c2121a004c45300fe01f40408d9b142e115c0048d991b5e17b42458da48233146c03d861700fe01f404085c3038606e410693371b5a366c50b82f505da19c46d08d9d1b5e1acc43489410602239208ac3a508a601fc03e80810b9a171499f821b038606e46cd8a170802115c6d78d990bda107c6d2411181c64c1c0e1826310f5038e03e808110e621d442083a510de038c43b811111060b1c43d87450a521d5c2439223116e21b2088c07f00fa4ab429181b90386086410d8da909b636ac00284811939038e07181038c32220a071c07d010214341638301252a1a1206ec2c71d4a075a06dc001074e221a067c007110d03360d7879b0add004e00992d08177022404580b90176331205ec06d098d0286820906507de3e8a049c5510a924c6c1b94035806a47fa035c4e30df222842a540678a76469a02dd1d11c4a171a01ac607241500be0599196804300842b1943a8043131c2b08ada80030df430c800706d6008430e806b0002184c543400180ce00040178487089e065c02d89310b12186c01a8aaa80d7184c87e8ab0805f18740a88001005e4d7c1b58613033204f422e856301263c3c8e98ea080cf001c3098aac80c7116c899405b86d624c4111881280872e1468a847f08f2402201cc039218a42ec2398d6a807300e485a84791aad00e6238847f1abd00d601a9185126213dc03b403592620dac111881307561abc348935f21fa0ea409884b1052e06b2000c00700724d7c54d8043000200d2021c6af0d26152c1b59421242207bc4984001a6be184c01c836b14d22a6c30c8ab321fa2adc23686af0d26152c2a4805107561a440218487025e0d5c09e8563004e0ea42128a2d00923b641f68001058a3b2c2048eee8087088c8c2812711b20aa46cf8e71155500e69af8007032e00e45488aa90c221834544852f0abe142c6474039800e4d7c54d86af0d261c5455440358c3a2a22017c1130c261abc1d386930053152c54c40218c26299a00dc037005e444c1d483b104560eb4676802900422e4400d82370d3e1bb48e792590b8602b401281691485006e1d483b104560eb4676802900420e8c01b9413005e059c00d91cb006a00e4307844122f500e61d683b100520ea41d188b7007100d61d483b10746504c1b283ad0a920f6401a869704ca4a241e24037805e0eb41d8891502ce0ea41158ced005200841d1803703c6079499f8237064212dc133854907b21a4c34b87130d5e0dbc01cca3503b900de01783a9076208ac1d68ced0052008400d8b910746473c92c80f101de00dc01c816e806f0e8c1d883a9006e0d9401cc4510c26233201bc3ad122a003c34f84b709b6014409781030522018a017c3a9076208ac1d68ced0052008400d854b251e1544349869b0d5e00e411b91cf015a00bc995844321ba0a4414492f8805f0ea41d683b119da00a4010822b0a962e4401c823724b218248e780f1019602b434986af00360c2c96192cf019e0e8c29f81b70a7a1a5c15e86370c7a47f416682ab00b600b44ce88b7005e03741ac8125017a00dc021806719aa11e4786406789022692021c23505ce0764136873322aa1b94021806702ae16fc19440679ab20b7c6b0404382c6467201bc23501ba0b9c125813b008609b439886f1191e31046458037185d010e7898ebb1e2a1b6c261403987520ec4115854b0d2e1544947801b17220d9413386370c121a1c0194029882e118a010c01b07620ea4115802100520ffc021803925fe148c08885c480730ea41d883a3008600841158039004200a434383b10c1e006c1d686370d2e0d5a021c01b004200a41d483b1045619543fa80428053019c157801b00424e3401440678036008401492ef0746019c447861e80cf008401483ad155e010c1d883a919da46fc02dc01b07520ec411585c512961aec05680e301de0b5c155863122c61af42a5404387520ec4115800f00360eb493e826f06ad00a601083a9076208ac1d180290073504c1b2402987520ec45c883a31e76008400d8ced04560eb42e18899237e50c428180b703c200a401a844321de187c140827d04f100d61ec809d09b100a644792fc8043006c1d883a9172233b411583a3075a0af4010860f0e16097430082af2602087c8df853b001e21c4035802907060a2419f8a8d01ba39241a680bd046a08ec39886d7049a00d401c845d195100a61d883a300420eb41d4822b0c1e33b4157801b0e164c040078abb0c0217440148b910cee46fc035853b10e2337c153831c80530b2418985a680430ea41d8822b19da2e4400d80210c660b3c02182c9055600a404583a300ce0a2402d827d00aa3cec08c405b87620ea45c88ced04560eb430f827f1f8a1fd402d835680cf0ea41d8822b19da006c31982cf00860b2414d83830142187c44e8c9900cd0286354867480cf006c31983b1075233b411583ad113a429c1ab404381d2175414580050d2614ec85386751aaa187a010c02900424c4c14b82d68043010c01483a900420b5c1d880e3129608aa010c2950041010e014808b0762) (ReplayFast.packedGroup 6 0x33e42b08486820f036c072c00710e5038e0038824817f036c43940a981b6041c1d180e301ca01fc040928b0ec21fbc54584530eba1e3c05f80cf0c0e0eb443a80a91eea146443b40e5875a045205fc0cf017e039430c893281cb0e8c06d80e500fe0204071928b020d039605f808301021d743de862d01ca114a08ac8830c1e21fa072c0cf01ca180c49140e58bfa033a05fc3a301ca02fa088c00901b601fc040882b251620b2072c0e5021f036c083c3ad10e50396041808124fe1f143b0807f2516038e1d6886e817f0eb455540a9810601f426440318b9a15442a5894d04ce171c2718a168013033c06d8009006101d68338fa507de410a018c3a500ea00c41b7807f010601f46f881bd1ec101d601880e500fe020c03e83e300ea02a4462888d077602fa054c0e5006201d41f1807f010601f405488a5076e02fe7b581bd1bf502a6072803100ea0f8c04183b918e901d603f88ab11ca2354449917d0ec21fbc8a3403180fe00c42c4810f01c601d4455889322fa461c5f140758062162408780e301ca0f8c05f807f015201d444683bb03123d6c0ff8381100d038e07280310b120ec4003887301c603941d881bf021e0ec4083845701ca00c405f807f02221dac3f38619222e22f418083f107ee0ed4403837106463d441229138822301fc03e80810e861d6c163928b0c3222f2087c0e5075e222a083c0e5006202fc03f8081020e2394462816f07c622941db8f46820f039401880bf00fe02040838163115601fc04083e311260ef47a3410781ca00c405f807f0102041c0b783e3111a0eec7a341078b1202a603f80811f4d00c603e8081021e00c405481bd1bbd038e03f8081109a211c7d388688153038c22980e5076202a40ab85fb122502a61d880e50062038c22981070b1e01fc041807d0102239443488c5071a1d743a387bd058e2504054862b126d041e018810f01ca04640de81070222045208cc58f0d66055208bc89307722232088c07d01020462083c8c511ca01f40408de125b2375c1db81191149038e2f58031021e01f4040841f037a4cc42a98ddc8063043c07283b100fa115c1c4887900620b6c07180c3032215f47ed86a30d42053c20f8453037a041c08881151b9a17b46fc41158d66239446283b71149044670785591b2d00c608781bd076203941c48031022218640ab810f10f201f47008e1b1c2a0454288850f0cfa37ac89c82ed2166005c30e8609022e215425688e8822300c431a83b10712115c087807d09e6075c088860308a6368c083411180fa386c1d884570222049429781af0a6d049603e86070916041c22940318c6a0ec408780e5035a076c0f3861902222b5c0184111876203940ab818f13e20444308860708a6191c494403189e6045c09286a10c0e00c414f41258c6a21e41c481b711ee068c092841f024d06de229811702ae18d443c845700fa4fd4159839b004e1a8c0db814f083e191c4728869114a1ab4180830f0405079e30c81db035a18d41d8810f01ca055c0f391392166091400381170d3a1a840db84530c8e222a0f3c3b101ca055c43c807d03ce16d40f4867d037236ca0f4c1b702ad079e03e8de71bfa1acc08a88e5060221a20edc1bd021d06b60d6810e835f02cc47b8854835b01f41d880e502aa0e240de81b91b8616cc70c410f876206b41c483b1035a115c072807f00fa06bc16d8269057202cc063802b048e1c64229841f03b6043c0f381e90bda38746cc410f8572091c03f807d1b5e043c26885e90b1e24a20f4d1412286115c03f81e70bda3cf479b8f390cfa1acc347894083cf0ae4123914100fe01f46d28f6909a21acc2f4892883b73e1c7a085ed1ef106be0d680e5076201fc03e80810c6a06bc6d68f8703ae3e0c30c93871eb219f44a088dd1f4e22f20d7c1af00fe01f460e81d789e624b426780e70c2e14c20d7c07f187e06b431a83b101ca06bc0dfc1570c1a244a0d7c1af0c3206de2c78940835f16d428781af01ba2394465858d11ee23420d7c85310d223dc2c6885681bb01f404080dc82af01fc03e808111aa247403a885b12324a2c93582c682ab01fc04088d5123a3dd403a410f80fe020c04088d5123a01d448b928b11ce18a2072c3b100f601fc04080070d3e043c704815502ae1bb449f923b05d206bc0f38f4f01ca094c17c89891e4606dc5958e1d097e3d3429d85b5079906de0f3807f0102195449693871e9a3d0c2da88d510b60c0448c40e587be03920d7c6330a41039603d80c9067e01fc04081e71e8a496407080e5068e0d143e041ad80fe020461d416f810201fc0b1c36f1e89055e03f808102aa0ec40878c3b1c121a7c2908633225a07c43ea877482ab043c34f83b102aa1484319893f225a0e643ba4155821e06f4713807d01021bb491d81e907c204661b78dd4821f0ec408781bd02320ec434f807f010602047a5852105ea4f7c041807f01023d2c1d88119223e009c3608f7f1ec23df42aa8925070245e208cc3b1021e1a7c003807f0106020489681191e963dac29084a11d02070c9c38f2d1eaa0fbc4394119876206f4087c69f010601f40408ddb142e148408c86ed225a043c2509044823301f404180811bb6285c08c92a8824f01f47008df90ab23642092c6b3123a162c487411986de37c208ac8dd12820ee445e411180fe020c04088dd1282))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac0a9809d02561264021803909f205548bd86c10cde01840c18ec70682158c4ac409180fe19ec55c814b00021a7c003810d0d56154405780ff00264cdc2ce803500d6027406b80910b3601fc55c814b024e43f42d7861d051204140a980cb0256010c01c89610d8219bc0ea8106835b02740d5c61d027105760ae81ab035a0afc7f384791fd106b68188479031906ae0ae847f08e6063415f8fec82bb06ac0ae82bf1a4e11c469241ab9a0a0afc691412b893204ac0d58d05058a329a0d5c15d058a32bc2388ca882bb341c2388d0c8257057423f847302563fb20aece0508f23f9c1628e0282970a6487e413b800e0ecc9bb88ba80ff01fc093c29121f90276521849502a5014e2248053021618ba03fc07f052a43f203fc69f0742027416b807f228a02a6007859d015101fe1d890fd05322ae41b7807f0c3a054c30483a1013a4cdc9048a4301e20a240218e250d3e000406580b101660af400785af074608cc1f0866f03aa131c083c49b012a052c093813b08b2041a0a5c0610ac6060a09dc45d024f04ec0938159024904ee763815d030504e63049436813b0ec404e4105a1fa1a7c30e86090532054c29981391485034687e836f070201fa04ecab907424cdc2cd859d00021a7c0038a1901a2035c4a680e7035a11b430c8533013a041487e813b06de053209dc00703f9034695c85cc80ff43f4000800f0d3e184c03f82950522054c0a582370356112c7c7859b01a22e441a583e124b204ec410801b089104ee00081ab01a2001c1d940d18296000487e807f000e182434f81ab046e3e3c712859b05220a640a982950c26003c10d827301a23e6c1d8804d094e3ae40ff40d18296000487e807f0c123c2c34f81ab0896003c11b8f8f0b36086c13981a51c4a054c14c8291052a241c0e191370382032431082d904060d342b1905d0276072c068874083570e940d541ff94b2019451b41ab829608dc00090fd00fe001c304829905220a5434f8613172233b4113925901e22e5c2e281ab02d201441d19055104e135c31a81fe8357052c00090fd00fe001c3048f0b046e089c07882910532054c1a68ced1722496414a800f010616241d184a7041a158c82e813b04860b140d58ea3144908364ed806513c1080e00384a6829743f400386130b9a052c26982950522003c34f85250a2e171c2ce827305ae389414c81ff894e3ae4515414b800243f403f80070c26173414c869f0c3211247f982a90a66039c0a581ff21be152a0ffc0070002184c34f90fd00fe0e94254415d82ba33da0a5d133029605a40fec161094d07ae00981690f4217320f4c00f010506fe00381be83cf015c1c1878483b73e3478f856b1f11075e003861d037f185455741bd874a0f8a096c0c70259061649881ef030906de88c8d1a832b16640ca89048363191455541af86da17e2051c6410c8e028a0d4c50d02a5020e0418007035106b630e81528353184c54f41a38bbe009c00b8ca506ee0eca0ccc47b02a5063e0f883e882df05bc326864317f905e65f6899317dd05be2a28bf48007001c00141638a5e42320adc3011ae5054e0cc8613086502fe05f819681b31a7c12c401980321a9433083fd0d890066203801880e303a499640198002073c30780190c26185410f80710446054c297843f257e49f484690d7083e314c2f6907e80e31854309860f00e208940b140718c26131c30a80190c1e056c0b1800f043a084c06c92bf00e249f486b85e708320a6c20182fa80e34afc00c91d10ba2001c3858d77073e01c496380c7096e245465c41638a5e10fc127908882b71744002865882af1b1c28286c482ab13e48df41458cd6007c35285250f4216740c5412799ce06a465441259b2606a475b4119885e08fa08bc00714e9045621a842082233ddc7b8847319d500260048d1c821f0024199410780122242081c0092221039600486fc81c7002436a40dda03a05e426340db88864372067cbcf00ae00cc27c8d512675025604a9362817f38441e440a98b3609ca051c84b043d024658480a28107001c551408185820b147e6407f8c3a0e0a03eca9513ca0244517407b80be056c0b28cda80632dec928400981b603940188009000e2102004c0070012033c03e861900f6220c0fb80dc80fb001c00480cf10da01f424381f701ba040a03ec0071572182430c888b08a60514441407ba1c2121a004c00901c500c60048007104a00c400380a901b601fc041807d10fa21cc08381968063033c040869f000e02a403d807f010645142c480310f4a15c443e4031800e02fc06783a30152002406d807f00fa1c7c3b0887300624ac4412886d036243840fb8486806301fc03e882b036206cc0f98030817f01fc04180bf0e3644a42b98007015221f205fc007017e002403f807d021e038c0d881f71021043e0408ab9019d020604081188063044c0184081815202041d6887c8103044408780cf01b601fc03e8081022a1e943d1871f0ec21fb40d8928b03ee0e8c22285931d3e43842b28116822302a40048833022a1e8c088411580fe020c2ba41118ebe0e8c088410783fa2ce2054c0a9000e0e8c43740a98012038c0548107022a04661d6888a822b001c0078196820f041c03f807d0102498c930871b22ea0e341da80a9019e0454003888a822b498c38f87b5000e1bb4436858921c2) (ReplayFast.packedGroup 6 0x1c1d480a500fa308a086cccd1df6072c77b40fd800e000408680fc8233024c51740fd81fa051400083ab06220c5c052830d000e000c444807d02323064536840507f6050c8e98ded04fe0c3a0a2c0010756001c4f280fd07f610141cf8007062200040f4821f098e000c4448a710232061c536813d02121c6c0d9808d153a075c9ba8489033e104c77b410994e244a48ba856f0ae60e3c2c48497053a470c7ff40fd8212000407e821e822741ec0fe908481fb0c6417f8001000e2afc07e87d10f2e001c18c8abb0c2a067c17741098002073a07ecabf1cc22aea001c001000e000c54e40dd827a4b4a033cabb03522a52002c4fd0321000e00080af00ce24c41d5800300ce24c40028001098e044c07e80070342152c03f8145211d019e089800501fa072403384c701ba089410985510a961cbc3498697021232e206ec11303920374033d1850a96061403341c98756166c2ce80fd0226072400187392615072607e811305c60f4400891f10672152a07ec40701f905162c98abe81fb044c1bd80dd898e007e2a885cd0b8e43bc0e48160800b007c089854b0d2e1a4c2a880dd044a084c1118109098e001465c40dd8a9614fc2a885c70b9a123c06e8b7f2329007e089854b0a7e154420385c706f617348ca84c7091e0582001c001000e012c0f48abb1112279400180fd03a20ea4517801f025b087c321839f1c7629c200fc001075203f42638a6d027a1a945cb81e9000227941cf8a71030e222420e801f03a228bc15b8fff20463ac454a818d028a480a07ec001075204b407e8aae825b00041d484c714da04f44f2888903d2087c10281d7073e04b40d0819f14e215740c387911d461d6c3ce8589071e15cc950829d092e47340c542058002087c1d48a2f0226131c536813d13ca012c55d8a95003208143f98550840b044c0d0803b033e06a42ae87910f2a1e343c184cb040a10ac20882ac847f134c0e34209832a082211dc3bb162508de78b88b50a6d01ee03f854a80bf01ec02f8f1b02b235aa119c5c301e24dac024423189ee48e2083c5930b162faa082c58f032a33e2051c015145e0e7c5388abf13ca2aec0498aaf088235dc082849702c6061c40c8edb0f4a028c3b083748127024c083420d94da0834538422f80fe018210ec8a714da083410bc39f14e1083626381e913ca061c3aa838a82bb058c0bc414b8cce05740a58b2682a7120c0a94205890a054a101c46f02a507fe23a815283fb11cc0a941fb88ee054a0e5c47902a5071623e8152838711fc0a941b18a22054a0d6c47102a506ae24081528343158c0a9419f88ba054a0cac55f02a5064e2b485ac832315a425d418d8ad2067a0c1c56907c906062b481a08107160404141798b06020a0b7c5850105058e257808282bb12cc041415b896a020a0aac5950105052e2cf80828277064c04141318a82020a095c5430105006e00d81528253012c17040318b8600c2093c039045d00fe025803e8087106c0214105a0a60a3a00ec4910ba9005655783a3153a0ec455f801d075229c453e83b9002a2a543078abb1112095c0a9850d0a76279412f85d1067a09940828689194a19043e6410594fa0ee444484c703ee0a344778a6d06c6087a00eca7101060ea455f8a7d07724d4c1d889e4802b2afc00a860f01262a741d48a7d0762279444489f527a2131c0fb86b70209005630783b113ca2afc55d83a314e2005400e8196802b0ec444483a314e2174438989e5157e0ea400a8a7d01060ee49a94015895e04c456a86650029029e54e8307155d003e35382bd1ffe074455d8a95001e065c28781cf014e020c29d8fdb24ce14bc62e40a7957643a424e87c30f7e1e8c3e7856d0d06162418088a714f9003e353800f010643a405387c50b121dcc36388a7076a36dc53e4107957e0744538835314da074453880a9020d04462878a94821b180455741078c42024c55f8abb00ae31c40ad836714f904161d18a70810301f46124025820a00946ec82bf1bc9009604082c2802b009400a802c820b3f346e282c11fa103fe0038a9481af064404140d186ba020a065d1d7010502be30781ce815318040e7409b8c02087a049cabf03622aea048c43f02c502160b7817880ff14ec0414065830207ea012c2ab1d19005600a84af268a0654012809b078501862bf80828093081404140438a8e2142020d07920e615ac7ae403981a22ae40a5812721fa01fc01c861d02a61864304836f052a06ac04e80410256039c030404194ba28e403289628073052c0d681ab00fe000433d80390a4a0c9c28f81531572052c87e869f09324e443048b970512018426380411086019442e40418296147c0a9804305ba14940208ab9024e000403f800f0d3e001c06b93370b3a1e840b080490af2021448a813a810b126c0b080930ac621640dd818d0306044485b88bb0c4248d2024c1c50091010634f8089008101860a58499024e1a7c095815d010a010605493368073184c33d8ab90296049c87e807f000e00e4320893f0b361874304836f052a06ac0828153013a039c09581ff090d00e633d8091034a010455c814b024e43f403f85af0c3a0a540d58153013a126401c84f902aa45ec08286c101ce19bc09580610306158c4ae40418122069433d8ab90296049c87e807f0b5e154409480ff008218741b782950512)) (q (ReplayFast.packedGroup 6 0x29608f80070dee029204fc0030002001c04f80590602065c052c0a5000e07e424340a98006000408b40a58006000400389dc813f000c000822b189502467c7813b234648e2047c0a1035a3dba040c609000501f60ca9080805b430486681cb1acd006e016801a80cf007c243402d80060eb401c8001002217342e3806b255a007406681ef00aa0e8c30488b7090e07b409f81a12459007603f816f0e2a07342a4401b80060eb401c80010022012c00ac00f00fe184c1ab40118746006c5c88f3a801f000c01c85cd1fe60332001c1cf001e001c00882af0005004600a800f800e003c0088a7c801f073c12c802d00fe0204307865d00ce0204007807d145e073c307801d0602074a00ec081039e183c12c802d00fe1974007938b00223094610923d15c5003e0e7808f003a35dc2158259005a01fc2e892f3022a0a0c04083a50116183c93684c70122003c1dc809f145d003e001801114822c540078b2e8123000c0088baf14ca302c007c1a10352436c73787d11b121e047d7800f043d00760168081074a023c12c81cf00fe022c30780030022024406b8261037606e408a85e925e610f493684c709f6007480e8383052a180406a84d5043e3c2c6008057033e109a00ec1cf0022096414c828b003a1804806835503cd02460168081011e09640e7807f022a04c2047c3a504b2073c04884350102183c00180a5011e0462052c259005a073c0488081014a06ec80c40a584b201fc0e7860f000605bc05288fb0526073c12c84350c2a1804088409184b200b403d8259005a01fc048808b810e022a048c259023a4fec0e74081805a073c12c807f0e2900b60168003145e020410f80af157e2aec2c98539102902060168a2f0006024400881cf152a2afc2c980a915760c046b781d10bfe0e94033807d27123084614808121661c1a054c5fb039d02460548091157d02a65178a71039e164c307918906022aea053d10d045d027e0338e6f157502460168002802302a4008408d85aa0302032cd3f20ee07f48404011800e2abc3078011013e000a008c08d00ca0044003809f00ae300426380910ac2065a048c09101b2433a048c2590ca2434408380ca811b0964048808d0005024603280111802015c1bd809f039e1854048409f84b202360eb80a680cb004412c812d011a461449884f70096027c1ad807700060e7c0324011837e02bc00840c180fe058c1cb80a28023096400880a7860e187a051c163045d027e12c808d2632073a008c09f08ce02bc05180a700220d6a053c0af087e14bc04f846701460dec10f819f20fd028e10f808d049e14bc21f819f217d027e12c853d0a92096421a81ce813714f42a44055928e0332016c007014d00660b1815d02de1a5c1bc4005814a05bc095802c800706fc00185af000a03fc0ca804b0a5e143c647400f833e054a001c003000b012c0e94003800a000c08f81cf000e2a541d881d1013607a4003809f0c8617644f240058006001c00c8197000e29f40f481d1152a127404f83851ffe28bc025820714da1a9c89a8521153a316c00780a3000a01548cf80c08033000c00c811e80ab190432180dd0d89006604f800703a207a400c82a1152a0eac44b89e48033001c5174003823e006400180f306da0152079c003076207a404f83850096001c10f888913ca2abc54e818704ae019c668819f187a32047f9818c80330ea4001c0f3000e065c00181e9000e006404f83ab13ca01f40c381b30e3644a407e40f3800e065c04f8385000e012c53e81cf145e06bc30a821f00ce436c73787d1076a0edc3cb8a6d0f32067c2f7409f800e055c04f83a513c9027e0bc800702b606940258a2f157629f403e8301155e1854033809f27620a8c632409f8096001c610808101e648cc04f853282f30e7c0ab415b8746055e0038a70827748e40ab80688107020c595813a829b072c7dd414599fa33ec0ff8cf682770b440fd90831ebe15ac83e413182de3964041412d86f60232092cc4f0a91044e0ef819c8223087c02b8c01050a044c1e74109836219fa07ed1590add0376352821e81b3065c0888aba8117022c0b740cd819a171a069c1550b8903361548192814b04c40ad816e814713fc0c84093827605e2046c08d075603341d480a50002001c049804b043a028c1da80b3016a4eda049c001000e0ea4517808d00960e7c04940a383d2012c0e88889145e2aec9cc812c811b0eac06680070752000405284c70006004406e92a109620e7c4d7804b16b229b453880a303d24dcc069818b030e087c235869301b2042409e81d70e36067c3b881b326ea0234209854f024a04040c040dd80220eac1d480dd05460eac1d48001098e001c001807d14da30648e9813d1835037605285c4819b000400389e4814b0eac00080a506ce09c406680010b12131c00389e5027a075c0d0879f030e085a066c0a506ce07a42c480070002131c1cf8271157e29c41de80dc814b03f4000804b075602940a2840d03e60e7c0668007014503362c48007000607a44f28a71030e03320a2c0a501fa0004263804b000e07c41d48145073e0f441e986c1029a20a43d08abb1dd229b20a2c0070756000402580a50147028c54e40a581fa029405980b1044a0ea4206839f076a000402583ab000e05141e8820c828b001c1f58a2f0022024a052c0010756) (ReplayFast.packedGroup 6 0x72c8284145828a06ac0fd8fbc805b00b409ac1351aba07fc6b44135835607ec86140f78b16047a041c00302ba02d4058807b0a96024491c931b0722063203cc0f101d202d405880b30056009c011801700f2118c040809d0222012c226808302ba000c113811d024a0ec41d280910197084c03f91d502c64112041c0f1016a01e404080070162020c06585c50442064c0a1807a8197001c07480f10222012c08e81a5024a041463681970362052c57a80d50776029a041c02b00f202d423180e901e20204025811d01ee2f3c10d8215238e04d40988c6d0d261a442a586390196020a09ac29105124c6c650854a81ef06940588739009602045e780f101d203bc0f980b50166435c11e82470536061408292e100fe064c2e2812507620e9416d8637092e07740fb8be1037d01e607880e9016a00ac08888d308c6027203bc11111a600ac00b800301ee05e40c08191074a054c0dc80d700ee4e5c2e6821b00f101de00b80f70302000c1d281530222234c0158179032206e406b81c7004e03b403c804b026a01da0e3c0b50552086403c40f7874a00ac04080f703231d9411540f7826203dc00181530532044446981558372035a09ac08101fa14940158765074a0614088811d0006234c00b81530372035c03c82970432418c04780a881fb00ac04087650222055446989f10a6e02cc076811d074a04ec06b80fd02ba06e207ec11102aa14dc07688d3005602043b289f1016604741d2813b01ae039c40d8017000e04c40828135028e05840e381bf030604a40b180fc82ab13e427b819109ea0314063802b0046005c1d281550466060407b8277279108ce062814f018a064406383a502aa0e94116c1b903b9053667d814d1f8108ae82d85c484531404079c46b23c6026a000c00101e5063e000818e815f0004057409180020242008c001002100e60008236800700e400141398272000a09fc001027d089e55c8002844b00048a64035806a000a006c00d000501660008058824f000c000812684470004192421f80023f2a10ec0010696000a10bc0010451083e000820e807f00fc001421380020e52106c0011301082699a8002840f00042d24205800245820fcc001116907de000894283eb00044a541f180020f520f4c0010459079e0008cec83cb00049b541df800227a20e9d1f5000507460008b90839f000451a41c980020b920dfc00112f506f600089968373000456141b380022b420d7d0fd000506a6000900c834b000478b41a380023d220c8c93f000506363768002831744b40014189800244220c3c00107650616356800283031a8c00141798d42000a0aec69f0005056e0008b5482af00045b1415580020f9a0a9c00107c5052e0008b5c827700041f0412d8002089a092c001045504560008a7a821300045b0410780022d9a082c3810005032e00080ca819300040de40bb80fe049403d40a7802a279a051c0c5016a031c27b810681174804053403b9e160f2a01bc1a1032a26fa00ac015009600ec24380a303ee022c0408ab703ae06840cf803700022adc0cf8abd090e0684676846921020a5482b8301002228c2045c001000600ec051804b007208ac30481d7000600e40cb848703ee3744a1b80bb01162aca05dc0030072065c34f81b124e60ad43d783b50dbe1b143208003007204240cb40a38006000401d8487002a29fc01c8197045607e42b0808114f2075c046c003286e022e0cf8fbc8077000c55c8003002a184c558403780763ef200ac0030c32000400a830714ee00541838aad0146000c00a808d060e075c45b80c9011601fc03d8487025a01ac0fb801d02de4db476e85cd006e2892045c00307021abc349808b017503266b88edb0fd6061c36f8a6f1ac60e8c51540bb80060e0435786930a920c1c0648589017503262e281cd045d02ee00193d107021abc349854b03ea0c1c35a87e30fd6141c36f85cd0b8a4cfc6b1868102e2055406482ff04ea0a6c1288a2a8147191455580010c82005435880bb03464f4424381f7020a16242c980a2820b000c0c481050c8e182445b8a68820b000c45b8a6a811b00540eb81970b1e0654025814b020a1eac3d4879d21c60f6c320808d07ba04ec93e8aad022a2aa20a5c001032a163c53d81b1022a08242dc84e914f219043d58aab249e1e7409dc4970ada058a046c0030c82065c2c786b1011a2aac32285fd1559023692785a1011902fe0008ced03ca064a00ac001000602040eb86b1017e04ec091804b1fe64b0c28480148247000400181230b8a173499f894b00d633b40748193013a01ec03f816f0c26320a09dc00303ae438430c861302762a3c0d48aac827702045338aa9000229dc0a58aac817f000c0eb8197027618641c0852f017e0654844414b8776477a09dc04b0002065c24381f91ba208ac29780bf1f8104c63578002825b00042e282330b8d04ae00180070c262a6208ec8b7000503de1b78002815703dc05581fd0ef10466001869f05ee3a2a08bc163029603f208ac1b10bb5000600080028223184c0014107a2be08ba07fc19d05a103f66de852e81e729ec55e823b14d503762c9858b137d0366575858f15f9035e06b80d91a8e070c84e40d9835a07f46a540d7a12e35140e5909281ab34d483581cb038641947859062819706d411540af939226044e288c91385))) (q (q (ReplayFast.packedGroup 6 0x75c00880170356020401d8009035e0cfc0fc863f1dee34e41458ffc802f31b40eb804b21f60044040803b2106047431f880a8023075c040803b210100361668044801300340eb81110102012c0038009103643ec10c821108d2004400c801b0396008c0bf801700c6073468480ff045d008e08881310d26001c0b88028803704440eb80110032012c87d80971ded006610882190312074c03180171a72070c8384017835a072c69b4011842208640eb804b21f6044484790810ece06240e9806300c90026637808103ae31b400b828b18a60174149800d02e205b4037811d022206bc0cc81ff0012084409884690d2641c477b8e891fb2152c03180f9007a08d40088047089237a420784c120fa038c2e284df0f0e064c24f400983ae07fc04080170516314c006817102da054402581af001247bc5ba801900ee408477b864f1d11006604081d708d100260eb81ff0332020400b828b18a60a4c14b800d02e205b403780e9023a054408881af0032002401d919308ca3a1c8318ef51fae103c087400980ee0b9c03b8ef7210a3a24820834103b21394004401982a60e941a44017802e34fc0e281fb20ee476c8404017833206ac0ff8d3723b634e2008c02b08ca009a006c1d70102012c0d7800708d2004400b8019042e08948e389a9003602dc0f181e1001a009c13f88f1211e4d9c06c401b844a04940eb8111010206bc003932d040a01c40568079013a00b4006827f02163b7c8e8829b1972021496a80dd0125006600b80110102075c2348111035e001c10491d1267e006410d80c9074a008c76f872f00ae32e40df40198102075c2348017002206bc104802703a209fc088812d24b203bc074829b00a6027200bc0110102075c2348111009606bc0038019024a07442e28209267e07d40c9801701de03a403d801b04fe0d0c14d4019802206bc00c85c5267e064c0e0807a8033047400c81af043e471c11280110102075c234811100964744060801701de03a413f829b013a026405e804f0a8e01840568431226637a2060d1c7044a1c3c02480bd0e5e48c42a840bd81ee00b200cc3a50022075c040804b035e001c09281d10b8a0824098933f03ea048c035818f03261a5400b8019118100460eb81110102012c0d7800701e204c434986950d22004409585490a9607340f28e71044607040e880fb02862302055c46903b902160d781530222020400380991dbe0552008c1d70096206c078820900b643ec0408469035e0ec41d180fb0022021204cc1af197206fc06a4085835e08b2041c9f1246e14dc2798060808b01140a0400981be002203bd06503fe41aa039c3f32195009e03b802680af01cc02b81ab03fe351a039cd492136072c85240579a9607ec84e4027813a0a4c088828b004e0cac0a98022804f027414c8c6d0096009c63781ff20e1009e02b82030332021486240258226034a011c1b9004642748528203212d008e011909b035a4252011c19903fe424a00bc00f000e005c03d80250046020a012c299035d008e00b807b0242008c00780ed00f21734003800d005602d423180810162009c0a480e101d602cc2d581a501a2044405d80c107620b6c14981dd027e00940de40178222003c14c8017007f152c3498130802f00fc2a381af002e008c01380b50056003c076872701c2135c1c391d5016601cc19682b1015617cc68d4073807e003c07681af002e008c01380b500561c9c07084d7070e475403c80b101d6001c0598183035204c40bc81b700e60a2c19b81a1090d020e0398142807f003c2a48693053204c2007c04b001e00fc15880170046009c8ea809900560cb400380b5010202c40598d1b02ba000c34e83a500fe48e447f80828043052c0c080211a65020e0d78027002e089c1488289025e020a01fc04b022200fc04080b5016619cc0c5800f0056005c04c800708ca01e40588027023a06440a783a5025e0f6403d81610e4e064c3fb80dd026a02ba01fc099001e001c0408079016a02c408e81a50322000c01f923900f60e940a140ab804e008c00b91d5056218e204cc099016a00ac04084650222234c04e80e7001e001c03c80b1004e005c1d28393023a04dc055814f11ae05844a7409981320a440d780bc8133003c04080b3013202f6088800f0056005c04088d3016a119406b800700f202c401383a5023a04dc0a788d702c2083204cc15d035e04a4144832a80ef0444469400f823a003a010c1fd20ad003e05a802b0102119403c80170222012c03b8021089a02ec04e800f0a5d008605880790222012c03b8191004e053c00380b3027602d4015808108ca1fdc010814300f6058491c818d037e0772010c111009601dc05880b30102009c01180170042057404883b10195008604c80b100f204440c88027029e02d4015808108ca03f401080f5052a02f2010c04b0222073401040fd813203f426b4191820a1ee20a3c15d012201ec978801c81fb02c40a780b3027648dc0e781dc8043141c04c8111009601dc05880b3027602d4015808108ca035c67a85490d2601fc04884d903ee06fc24b84e10042217a03bc0b500560204232802711a602740a3807701fa14ba0a3c0b500560204232809d01ce02c4059813b01ae001c03c8027002e066c09b80ab03be06bc082814702c2131a0c0c1ad038634ba0a5cd2d209e) (ReplayFast.packedGroup 6 0xcec19683a500d6007406680c3001a121c00d811d2842020402080070003017c00a89e10002029a00bc003000e006c01f8009016602c405a816b032601fc2a4802d074a07aa007c04100f615442a58017016202d400793c101b6008c001819302d5008e2a8804d003600a40258041001214bc07a83a50249005e00483a5002d007e0d085931929005e2a586970aa201ec040803b00360474a10804b0222001c005800303ea141c6a88017003e00c40e880330c6e00ac0d080ae803f001c00d8066802f152c29f807b003601ac08985c68017001c00d811d28420104092811a801304440eb80410012001c00d801f0006065c0058127002e081c008401f8272002200bc11d0096000c08c853680170024003811d02ba02d413d8017013a0204005401780120574003811d016a09ec05683c7003e12a40168051001e005c0148f970a4e061a00fc00902ba047400180b1012201ea005c009023a012c001815d023227c4017800b0ce6087200bc009023a012c00189f1028d002608e81d70012005c2d7801b0346471c8e880450102054c055400983ae005c2d78153009e008c00f8069001216da00fc0170b5e054c03f807b0116010402b801f009208bc56992f08047013c011807b0116011c02080268047010400b81950b1616bc034804f1f8600d4755803f000e35a40af81bf02f64aac39c8f85016203140d3802303be08fc2984035802e065402380411e3235a40ac8034809f00fc00b85af0a921a6c03f804100d206542c58d69217207140fe90cd1fa6430a013c01b010200a401381bf039204fc0d0809500a63ef478786d32021005e00b80458222073a01ac01b037d005e0eb8009002d007e27b923715a60e5a004c153007e00242a485510d363f4c02240098012054c2b3801b2842012c90b81dc803301a407b8d4d2152072c84f400982a6006401a8009000e006c00f83d6801312340038153008e00240f6801b090d00d60a980190b8e00d42a881d7008b002406b40358ace026c01a40198102170c31f81dd09ea03ca00bc153002e02042e28229009d005e00b8153010218fc00c81d70076077402b8e5d008a1cba00cc0810a92154403f801900d203cc0ee40178b9a047a000c11d0002191c00b4053833e06846ad4001800e0004323804b0229000600386b100360f5c1dd833f0c8e012c0008197027a4b4c36e8360809f075c0208056801305d40044047a3b20022022c1770011010614c8008807f0614004403d85220022016c051000e00f40168441038200240038173030a05a201ec00902e606d4450402d801202040c2802d000e151c0288173007a05bc0b181c120a900f6004803d02e607046508003024a02fc2e2403d801200b42a3816702e603c426681b3024e07940b781c101f6047401581dd03420832016c009000e151c0b981c106ad00ae64a8c410ad601ca014c2950011009e1448008804b0c141208239255d008e13d80bc803704140044011828a0532005c091001500362f986768017012c08b852e8013075c08e800b001a31b4040804b035e00244f892370022056c083819526c900460cf8009001a31b4040820b00fa047a004c00b002200340048111035e04c434986910b8e006c2c4800b0022003463681110102012c0d781071e12055c1bc81cd0a9202a200dc10922b24d02005c00d18da06bc0058009009600e409886930222054c02a801b0a9204aa00dc1cd072605ba005c00d18da0024040820b0016023c00d802321de0092011c00d18da006c040820b0012002c0508f6f02621a4c01185490a9604cc2ab8ec280470034636801b0096008c0988691051602041058009001602840478111035e001c6298025039a018c469837900ea033c013817d1a120e941d881bb027e0ae40ea903d20de4a94181901e804f07bc0e94025a0c640fc1f78fa080470034636801b00120204105800b01423dbc04780230aae154c9a58ecc804706bc025800d18da03b400485c702621a4c041853709e627c40888739029e4aac8dc80408037003463680090096006c40981911a0227c200dc00900163dbc00d94211c4a171c4d4401b80123dbc0068c6d0102082c05081cb0aae4d2c663400b852e0bfc0068c6d00960a1c00d933309ba00240068c6d009627c43dc82cb00da0204105824b002206bc06a810d18a6083c0ec800b05ce039410087d68037003463680810416004400481af0b8e1624409805b00da03540868c530682261c9a08982802f012c20540118102012c0038ab30256067c09886930a9200346368081041600247d19081002205440b290ef1a7100460988693009606bc00383d724da00544f1400d83ae02040068f0b18de07fc635400d8a0e0024040800d20ee3ea410190812412423c2e585b5023d00362838009010206640ff907108d248242e581ff20e2140483c85b1023d0026095811d002200240eb8081035e07e400b80d5027e00fc00c8131001a3cba00cc1a3024207a2006c0090c7e00fc06281d7022204c434a801900c604840068025033a028a006c1af001207e406381110102012c1ce83a321ae003439f4019874a079a00bc1d7222600fa008c01903ae004400b81ab0332020401d800909ba02d40d790711a721cbc8898297051605440b68e890a96410462982d31dee03e406f82dd03f2040c0ec90648033)) (q (ReplayFast.packedGroup 4 0x1c00d800f00020034002801500220404450819d00a227c404e4015807e05a4297809c8023001400d8001001a0494040803b0082005400b8351014a004200bc00907460014007801b001a0004040803b023a00f4014804b0082027401086f5002e0e4401c8125000e00646e3809f00b2023452e4019832a065a00bc09d13e208c40c680d701ee32540ca81a1041d0056007801b000e00340a18111002a14fc021833509b1005601f804b01020004003800f0036003448a800500120e8c37c88270222415400a803b002e0e440c6811d2842010401580370032007c0ca820e802f00fc02580810002001c007801b001a2454002800907461be4413811120aa152400a86210982049401d811d284200f40148041002e00440ed894d024a009422384f10dde1cec1528f931d7e15547ca4017801a0004088801b03e100560048069002a47f49bd401580120c2425086c4800b001c007801b001a24540a18081022200fc03f80bb0df241544508163000900361d28008800300241d2800d0a9201fc001801b000e000405f84870a9201fc0018111002a007c5104015800e0052000c0070a9201fc02080810006006c08e942100960aa406680c30cee0004243400d810200ec00780170006012c088800700360024021802d00a2173415485c70a66) (q (ReplayFast.packedGroup 1 0x75c003811d000200240018004801302e405b8089010e006c00491eb074a0e740099358800b0004003801b00120e94009800a8003020401d804b0082) (ReplayFast.packedGroup 0 0xe00040888a988003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31838 : (runProg 6 (evenMask 217) (s31838,get4 s31838 0) p31838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 23] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 43] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [57] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h84 h94 h107 h108 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s31838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R (R Z7593 u28 28) u108 108),(R u1 Z3 1)⟩,⟨Z778,Z4990,Z778,Z778⟩,⟨Z1638,(R Z5864 u60 60),Z1638,Z1638⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7006,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4302 u26 26),(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),(R Z5352 u26 26),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1836,(R u58 Z6633 58),Z1836,Z1836⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7124 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4582 u42 42) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5508 u60 60),Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z6794,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3388,Z7258,Z3388,Z3388⟩⟩,⟨⟨(R Z597 u108 108),(R Z4807 u50 50),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5687 u50 50),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6897 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3654,(R Z7388 u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4046,(R Z7645 u28 28),(R u65 Z28 65)⟩,⟨Z802,(R Z5046 u50 50),Z802,Z802⟩,⟨(R u65 Z1700 65),(R u58 Z6057 58),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,Z7040,Z2719,Z2719⟩⟩,⟨⟨Z295,(R Z4362 u60 60),Z7781,Z295⟩,⟨Z1032,(R Z5392 u26 26),Z1032,Z1032⟩,⟨Z1894,Z6717,Z1894,Z1894⟩,⟨(R u121 Z3046 121),(R Z7154 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z479,(R Z4675 u50 50),Z479,Z479⟩,⟨(R u121 Z1270 121),(R Z5570 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,Z6820,Z2068,Z2068⟩,⟨Z3469,Z7294,Z3469,Z3469⟩⟩,⟨⟨Z650,Z4852,Z650,Z650⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5715 u42 42) u60 60),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2443,Z6923,Z2443,Z2443⟩,⟨Z3738,(R Z7445 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4191 u26 26),(R Z7690 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z5233 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,(R (R u58 Z6277 58) u108 108),Z1755,Z1755⟩,⟨Z2825,Z7059,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4414 u60 60),Z7824,(R u71 Z329 71)⟩,⟨Z1079,Z5419,Z1079,Z1079⟩,⟨Z1924,Z6743,Z1924,Z1924⟩,⟨Z3257,Z7191,Z3257,Z3257⟩⟩,⟨⟨Z514,Z4727,Z514,Z514⟩,⟨Z1358,Z5597,Z1358,Z1358⟩,⟨(R u121 Z2126 121),(R Z6845 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3524,Z7329,Z3524,Z3524⟩⟩,⟨⟨(R u94 Z690 94),(R Z4889 u50 50),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1574,(R (R Z5778 u42 42) u50 50),Z1574,Z1574⟩,⟨(R (R Z2480 u46 46) u64 64),Z6943,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3806,(R Z7479 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4240,(R Z7729 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),(R Z5308 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,(R u58 Z6489 58),Z1788,Z1788⟩,⟨Z2862,Z7087,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z361 71),(R Z4464 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5462 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z6768,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3337,(R Z7228 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z559,(R Z4778 u50 50),Z559,Z559⟩,⟨(R u84 Z1422 84),(R Z5642 u50 50),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u43 Z2249 43),Z6869,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3596,(R Z7356 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),(R Z4947 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,Z5836,Z1600,Z1600⟩,⟨Z2556,Z6981,Z2556,Z2556⟩,⟨Z3875,Z7531,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3996,Z7605,(R u1 Z7 1)⟩,⟨Z783,Z4998,Z783,Z783⟩,⟨(R u94 Z1646 94),(R Z5871 u60 60),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7017,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4308 u26 26) u60 60),(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5358 u26 26),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1847 116),(R u58 Z6653 58),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2911 116),(R Z7130 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4639,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z5515 u50 50),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2035,Z6800,Z2035,Z2035⟩,⟨Z3422,Z7267,Z3422,Z3422⟩⟩,⟨⟨Z620,Z4813,Z620,Z620⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z5696 u50 50) u60 60),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2401,Z6903,Z2401,Z2401⟩,⟨Z3668,Z7405,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4064,Z7653,(R u65 Z32 65)⟩,⟨Z806,(R (R Z5198 u26 26) u42 42),Z806,Z806⟩,⟨Z1706,(R u58 Z6089 58),Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z7044,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4370,(R Z7791 u108 108),(R u7 Z314 7)⟩,⟨Z1053,(R (R Z5403 u26 26) u50 50),Z1053,Z1053⟩,⟨Z1900,Z6724,Z1900,Z1900⟩,⟨(R u121 Z3059 121),(R Z7163 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,(R Z4691 u50 50),Z484,Z484⟩,⟨(R u121 Z1277 121),(R Z5579 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2073,Z6828,Z2073,Z2073⟩,⟨Z3473,Z7299,Z3473,Z3473⟩⟩,⟨⟨Z654,(R Z4861 u42 42),Z654,Z654⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5738 u50 50),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2451,Z6927,Z2451,Z2451⟩,⟨Z3758,(R (R Z7449 u28 28) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4200,(R Z7696 u28 28),(R u65 Z66 65)⟩,⟨Z859,Z5246,Z859,Z859⟩,⟨Z1759,(R u58 Z6329 58),Z1759,Z1759⟩,⟨Z2833,Z7065,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z333 71),Z4422,(R Z7833 u108 108),(R u71 Z333 71)⟩,⟨(R u94 Z1104 94),Z5426,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6750,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7195,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z541 u107 107),Z4738,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1374,(R Z5612 u42 42),Z1374,Z1374⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6851,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3545,Z7336,Z3545,Z3545⟩⟩,⟨⟨Z705,(R Z4893 u50 50),Z705,Z705⟩,⟨Z1582,(R Z5782 u42 42),Z1582,Z1582⟩,⟨(R (R Z2504 u110 110) u128 128),Z6959,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3824,(R Z7497 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4251,(R Z7736 u28 28),(R Z162 u20 20)⟩,⟨Z915,(R Z5322 u26 26),Z915,Z915⟩,⟨(R Z1816 u107 107),(R u58 Z6521 58),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2866,Z7099,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z365 71),Z4471,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z5485,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z6773,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3353,(R Z7238 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z574,(R Z4788 u26 26),Z574,Z574⟩,⟨Z1426,Z5647,Z1426,Z1426⟩,⟨Z2295,(R Z6878 u108 108),Z2295,Z2295⟩,⟨Z3614,Z7363,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),Z4952,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,Z5851,Z1604,Z1604⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6988 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3883,(R Z7542 u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4011 u42 42),(R Z7614 u108 108),(R u65 Z19 65)⟩,⟨Z791,(R Z5010 u60 60),Z791,Z791⟩,⟨(R u1 Z1663 1),(R u58 Z5985 58),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2706 116),(R Z7023 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z267,Z4318,(R (R Z7765 u28 28) u108 108),Z267⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5368 u26 26),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1860 116),(R u58 Z6677 58),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2955 121),(R Z7136 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z436,Z4648,Z436,Z436⟩,⟨(R u84 Z1219 84),(R Z5530 u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2047,Z6807,Z2047,Z2047⟩,⟨Z3428,Z7275,Z3428,Z3428⟩⟩,⟨⟨Z632,Z4831,Z632,Z632⟩,⟨(R u94 Z1475 94),Z5701,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u43 Z2412 43),Z6908,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3718,Z7423,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4076,Z7660,(R u1 Z36 1)⟩,⟨Z810,(R Z5207 u26 26),Z810,Z810⟩,⟨Z1743,(R u58 Z6173 58),Z1743,Z1743⟩,⟨Z2758,Z7048,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z320 71),Z4392,(R Z7799 u108 108),(R u71 Z320 71)⟩,⟨Z1067,(R (R Z5407 u26 26) u50 50),Z1067,Z1067⟩,⟨Z1908,Z6731,Z1908,Z1908⟩,⟨Z3211,Z7176,Z3211,Z3211⟩⟩,⟨⟨Z488,Z4710,Z488,Z488⟩,⟨(R u94 Z1315 94),(R Z5586 u60 60),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2078,Z6833,Z2078,Z2078⟩,⟨Z3500,(R Z7310 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4877 u50 50),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5762 u42 42) u50 50),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2459,Z6934,Z2459,Z2459⟩,⟨Z3762,(R Z7457 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4208,(R Z7708 u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R (R Z5271 u42 42) u50 50),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,(R (R u58 Z6385 58) u108 108),Z1763,Z1763⟩,⟨Z2850,(R Z7072 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z337 7),Z4439,(R Z7850 u108 108),(R u7 Z337 7)⟩,⟨(R u94 Z1113 94),Z5436,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1957,Z6756,Z1957,Z1957⟩,⟨Z3319,Z7203,Z3319,Z3319⟩⟩,⟨⟨Z546,Z4746,Z546,Z546⟩,⟨Z1386,(R Z5630 u60 60),Z1386,Z1386⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6856,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3550,(R Z7343 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),(R Z4903 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,(R (R Z5786 u42 42) u60 60),Z1586,Z1586⟩,⟨(R u121 Z2538 121),(R Z6967 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3828,Z7515,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4262 u26 26),(R Z7741 u28 28),(R u84 Z183 84)⟩,⟨(R Z942 u20 20),(R (R Z5338 u26 26) u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1820,(R u58 (R Z6565 u28 28) 58),Z1820,Z1820⟩,⟨Z2873,Z7107,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z369 71),(R Z4490 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5493,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z6783 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3373,Z7245,Z3373,Z3373⟩⟩,⟨⟨Z583,(R (R Z4793 u26 26) u50 50),Z583,Z583⟩,⟨Z1430,Z5658,Z1430,Z1430⟩,⟨(R (R Z2319 u46 46) u61 61),Z6888,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3618,(R Z7373 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z751 71),Z4965,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5855 u50 50) u60 60),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),(R Z6995 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3895,(R Z7561 u108 108),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R Z7633 u28 28),(R u65 Z23 65)⟩,⟨Z797,Z5037,Z797,Z797⟩,⟨(R u65 Z1692 65),(R u58 Z6029 58),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7033 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z288,Z4340,Z7775,Z288⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1873,Z6713,Z1873,Z1873⟩,⟨(R u121 Z2962 121),(R Z7148 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z469,Z4663,Z469,Z469⟩,⟨(R u84 Z1226 84),(R (R Z5549 u42 42) u60 60),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2059,Z6813,Z2059,Z2059⟩,⟨Z3446,(R Z7287 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z644,(R Z4839 u42 42),Z644,Z644⟩,⟨Z1487,(R Z5705 u60 60),Z1487,Z1487⟩,⟨Z2431,Z6919,Z2431,Z2431⟩,⟨Z3729,Z7438,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4114 u60 60),(R Z7678 u108 108),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z5219,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R u58 Z6213 58),Z1750,Z1750⟩,⟨(R (R Z2767 u118 118) u125 125),Z7055,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4408,(R Z7812 u108 108),(R u71 Z325 71)⟩,⟨Z1074,(R (R Z5413 u26 26) u60 60),Z1074,Z1074⟩,⟨Z1920,(R Z6738 u28 28),Z1920,Z1920⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7182,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z492,Z4720,Z492,Z492⟩,⟨Z1328,(R Z5592 u50 50),Z1328,Z1328⟩,⟨Z2082,(R Z6841 u28 28),Z2082,Z2082⟩,⟨Z3506,Z7323,Z3506,Z3506⟩⟩,⟨⟨(R u94 Z681 94),Z4884,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1557,(R (R Z5774 u42 42) u50 50),Z1557,Z1557⟩,⟨(R (R Z2475 u46 46) u64 64),Z6938,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3787,(R Z7464 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4226,Z7715,(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,(R Z5298 u50 50),Z899,Z899⟩,⟨(R u43 Z1770 43),(R u58 Z6465 58),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2855,Z7076,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z341 7),Z4456,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z5441 u60 60),Z1129,Z1129⟩,⟨(R (R Z1975 u110 110) u118 118),Z6761,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3325,(R Z7211 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z551,Z4769,Z551,Z551⟩,⟨Z1390,Z5637,Z1390,Z1390⟩,⟨(R u43 Z2207 43),Z6864,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3589,Z7350,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R Z4935 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1594,(R Z5823 u50 50),Z1594,Z1594⟩,⟨(R u121 Z2547 121),Z6975,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,(R Z7524 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4274 u26 26) u42 42),(R Z7745 u28 28),Z189⟩,⟨(R u84 Z947 84),(R Z5347 u26 26),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1827,(R (R u58 Z6585 58) u108 108),Z1827,Z1827⟩,⟨Z2877,(R Z7114 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z389 1),(R Z4506 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5498 u50 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z6787,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3382,(R Z7252 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z593,(R Z4798 u26 26),Z593,Z593⟩,⟨Z1436,(R (R Z5670 u42 42) u60 60),Z1436,Z1436⟩,⟨Z2334,Z6892,Z2334,Z2334⟩,⟨Z3642,Z7380,Z3642,Z3642⟩⟩,⟨⟨Z771,Z4978,Z771,Z771⟩,⟨(R u94 Z1633 94),(R Z5859 u50 50),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2665,Z7002,Z2665,Z2665⟩,⟨Z3974,(R Z7584 u108 108),Z3974,Z3974⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3992,(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨Z779,Z4991,Z779,Z779⟩,⟨Z1640,(R Z5866 u60 60),Z1640,Z1640⟩,⟨(R u116 Z2697 116),Z7009,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4303 u26 26),(R Z7751 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5353 u26 26) u42 42),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1839 u52 52),(R (R u58 Z6637 58) u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7127,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4584 u42 42) u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,Z5509,Z1198,Z1198⟩,⟨(R u71 Z2022 71),Z6795,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3390,(R Z7261 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z598 u108 108),Z4808,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1443,(R Z5691 u60 60),Z1443,Z1443⟩,⟨(R (R Z2345 u110 110) u125 125),Z6900,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3656,Z7389,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4048,(R Z7647 u28 28),(R u65 Z29 65)⟩,⟨Z803,(R Z5054 u60 60),Z803,Z803⟩,⟨(R u65 Z1701 65),(R u58 (R Z6061 u28 28) 58),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,Z7041,Z2735,Z2735⟩⟩,⟨⟨Z296,(R Z4364 u60 60),(R Z7783 u108 108),Z296⟩,⟨Z1044,(R (R Z5395 u26 26) u60 60),Z1044,Z1044⟩,⟨Z1897,Z6719,Z1897,Z1897⟩,⟨(R u121 Z3048 121),Z7155,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z480,(R Z4683 u50 50),Z480,Z480⟩,⟨(R u121 Z1271 121),Z5571,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2070,Z6821,Z2070,Z2070⟩,⟨Z3470,Z7295,Z3470,Z3470⟩⟩,⟨⟨Z651,(R Z4853 u50 50),Z651,Z651⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5726 u50 50),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2448 u107 107),Z6924,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3739,(R Z7446 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R Z7691 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z5234,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,(R u58 Z6305 58),Z1756,Z1756⟩,⟨Z2826,Z7060,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z330 71),(R Z4416 u60 60),(R Z7827 u108 108),(R u71 Z330 71)⟩,⟨Z1082,(R Z5421 u42 42),Z1082,Z1082⟩,⟨Z1928,(R Z6744 u108 108),Z1928,Z1928⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7192 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z522,(R Z4732 u60 60),Z522,Z522⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5603,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2128 121),(R Z6847 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3528,Z7332,Z3528,Z3528⟩⟩,⟨⟨(R u94 Z692 94),(R Z4890 u50 50),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1578,(R Z5779 u42 42),Z1578,Z1578⟩,⟨Z2489,Z6945,Z2489,Z2489⟩,⟨Z3808,(R Z7483 u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4242,(R Z7733 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R Z5310 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1813 u107 107),(R u58 Z6497 58),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2863,Z7095,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z362 71),Z4466,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R (R Z5467 u42 42) u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z6769 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3341,Z7231,Z3341,Z3341⟩⟩,⟨⟨Z561,Z4781,Z561,Z561⟩,⟨Z1423,Z5643,Z1423,Z1423⟩,⟨(R u43 Z2251 43),(R Z6870 u108 108),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3606,(R (R Z7358 u28 28) u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z739 71),(R Z4949 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1601,(R Z5837 u60 60),Z1601,Z1601⟩,⟨(R u116 Z2589 116),(R Z6982 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3880,Z7532,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R Z7608 u108 108),(R u1 Z15 1)⟩,⟨Z784,(R Z5000 u60 60),Z784,Z784⟩,⟨Z1649,(R Z5872 u60 60),Z1649,Z1649⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7018 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4311 u26 26),(R Z7760 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5360 u26 26),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1850 116),(R (R u58 Z6657 58) u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2914,(R Z7131 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z428 65),(R Z4642 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5516,Z1212,Z1212⟩,⟨Z2041,Z6801,Z2041,Z2041⟩,⟨Z3424,(R Z7268 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z621,(R Z4820 u50 50),Z621,Z621⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5698,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u43 Z2402 43),Z6905,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3670,(R Z7407 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4067,Z7654,(R u65 Z33 65)⟩,⟨Z807,(R (R Z5202 u26 26) u50 50),Z807,Z807⟩,⟨Z1712,(R u58 Z6125 58),Z1712,Z1712⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),Z7045,(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4371,(R Z7793 u108 108),(R u7 Z317 7)⟩,⟨Z1056,(R (R Z5404 u26 26) u50 50),Z1056,Z1056⟩,⟨Z1902,Z6725,Z1902,Z1902⟩,⟨(R Z3069 u107 107),(R Z7167 u108 108),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z485,(R Z4702 u60 60),Z485,Z485⟩,⟨(R u121 Z1279 121),Z5580,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2074,Z6830,Z2074,Z2074⟩,⟨Z3489,Z7300,Z3489,Z3489⟩⟩,⟨⟨Z657,(R (R Z4862 u42 42) u50 50),Z657,Z657⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z5741 u50 50) u60 60),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R Z2452 u107 107),(R Z6928 u108 108),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3759,(R Z7450 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4202,Z7698,(R u65 Z67 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5252 u50 50),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1760,(R (R u58 Z6333 58) u108 108),Z1760,Z1760⟩,⟨Z2834,Z7069,Z2834,Z2834⟩⟩,⟨⟨Z334,Z4427,(R Z7837 u108 108),Z334⟩,⟨Z1105,(R Z5429 u60 60),Z1105,Z1105⟩,⟨(R (R Z1950 u46 46) u54 54),Z6753,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z3263 u125 125),(R Z7198 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z543 u107 107),Z4739,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1379,(R (R Z5615 u42 42) u60 60),Z1379,Z1379⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6852 u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3546,Z7337,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),(R Z4896 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1583,(R Z5783 u42 42),Z1583,Z1583⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6961 u28 28),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3825,(R Z7502 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z163,Z4252,(R (R Z7737 u28 28) u108 108),Z163⟩,⟨Z928,(R Z5324 u26 26),Z928,Z928⟩,⟨(R Z1817 u107 107),(R u58 (R Z6541 u28 28) 58),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2868,Z7101,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z366 71),Z4472,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5489,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R Z6775 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3355,Z7239,Z3355,Z3355⟩⟩,⟨⟨Z575,(R (R Z4789 u26 26) u42 42),Z575,Z575⟩,⟨Z1427,(R Z5648 u60 60),Z1427,Z1427⟩,⟨Z2310,(R Z6880 u108 108),Z2310,Z2310⟩,⟨Z3615,Z7364,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),Z4953,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1605,(R Z5852 u60 60),Z1605,Z1605⟩,⟨Z2613,Z6989,Z2613,Z2613⟩,⟨Z3884,Z7547,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4020,Z7617,(R u65 Z20 65)⟩,⟨Z794,(R (R Z5015 u42 42) u50 50),Z794,Z794⟩,⟨(R u1 Z1666 1),(R u58 Z5993 58),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7027 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z268,Z4319,Z7769,Z268⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5370 u26 26),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1863 116),(R u58 Z6685 58),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2956 121),(R Z7141 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R Z4651 u50 50),Z440,Z440⟩,⟨(R u84 Z1221 84),Z5531,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2048,(R Z6808 u28 28),Z2048,Z2048⟩,⟨Z3441,(R Z7279 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z635,(R Z4832 u50 50),Z635,Z635⟩,⟨(R u94 Z1476 94),Z5702,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u43 Z2413 43),Z6910,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3719,(R Z7430 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4091,(R Z7663 u108 108),(R u1 Z37 1)⟩,⟨Z811,Z5208,Z811,Z811⟩,⟨Z1744,(R u58 Z6185 58),Z1744,Z1744⟩,⟨Z2761,(R Z7049 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),Z4396,Z7800,(R u71 Z321 71)⟩,⟨Z1070,(R Z5409 u26 26),Z1070,Z1070⟩,⟨Z1911,Z6732,Z1911,Z1911⟩,⟨Z3231,(R Z7178 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z489,Z4711,Z489,Z489⟩,⟨(R u94 Z1319 94),Z5587,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2079,(R Z6835 u108 108),Z2079,Z2079⟩,⟨Z3501,Z7313,Z3501,Z3501⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4881 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1547 94),(R (R Z5766 u42 42) u60 60),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2461,Z6935,Z2461,Z2461⟩,⟨Z3763,Z7458,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,Z7712,(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R (R Z5275 u42 42) u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1764,(R u58 (R Z6409 u28 28) 58),Z1764,Z1764⟩,⟨Z2852,Z7073,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z338 7),Z4440,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1116 94),(R Z5437 u50 50),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1963,Z6757,Z1963,Z1963⟩,⟨Z3320,Z7204,Z3320,Z3320⟩⟩,⟨⟨Z547,Z4748,Z547,Z547⟩,⟨Z1387,(R Z5632 u50 50),Z1387,Z1387⟩,⟨(R u43 Z2194 43),Z6858,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3572,Z7346,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),Z4924,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,(R Z5787 u42 42),Z1588,Z1588⟩,⟨(R u121 Z2541 121),Z6968,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3829,(R Z7518 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4263 u26 26),(R Z7742 u28 28),(R u84 Z184 84)⟩,⟨Z943,(R Z5340 u26 26),Z943,Z943⟩,⟨Z1822,(R u58 Z6569 58),Z1822,Z1822⟩,⟨Z2874,(R Z7108 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z370 71),Z4494,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5494 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z6784,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3375,(R Z7248 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z584,(R Z4794 u26 26),Z584,Z584⟩,⟨(R u84 Z1431 84),(R Z5661 u60 60),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z6889,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3619,Z7377,Z3619,Z3619⟩⟩,⟨⟨Z758,Z4966,Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5856 u50 50),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2644 116),(R Z6996 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3907,Z7572,Z3907,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,Z7636,(R u65 Z25 65)⟩,⟨Z799,(R Z5040 u60 60),Z799,Z799⟩,⟨(R u65 Z1694 65),(R u58 Z6033 58),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7035,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z289,Z4342,Z7777,Z289⟩,⟨(R u84 Z1017 84),(R (R Z5377 u26 26) u42 42),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1876,Z6714,Z1876,Z1876⟩,⟨(R u121 Z2963 121),Z7151,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z470,(R Z4666 u60 60),Z470,Z470⟩,⟨(R u84 Z1227 84),(R Z5550 u42 42),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2061,(R Z6814 u108 108),Z2061,Z2061⟩,⟨Z3451,(R Z7289 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z646,Z4842,Z646,Z646⟩,⟨Z1490,Z5706,Z1490,Z1490⟩,⟨Z2435,Z6920,Z2435,Z2435⟩,⟨Z3733,(R Z7440 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4116 u60 60),(R Z7682 u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R Z5220 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,(R u58 Z6245 58),Z1751,Z1751⟩,⟨(R (R Z2769 u118 118) u125 125),Z7056,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4410,(R Z7814 u108 108),(R u71 Z326 71)⟩,⟨Z1075,(R (R Z5415 u26 26) u60 60),Z1075,Z1075⟩,⟨Z1921,Z6739,Z1921,Z1921⟩,⟨Z3254,(R Z7184 u108 108),Z3254,Z3254⟩⟩,⟨⟨Z499,(R Z4722 u60 60),Z499,Z499⟩,⟨(R u94 Z1331 94),Z5593,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 Z2115 121),(R Z6842 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3517,Z7325,Z3517,Z3517⟩⟩,⟨⟨(R u94 Z684 94),Z4886,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1560,(R (R Z5775 u42 42) u50 50),Z1560,Z1560⟩,⟨(R (R Z2477 u46 46) u64 64),Z6939,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3789,Z7469,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4227,(R Z7719 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5301 u50 50) u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,(R u58 Z6469 58),Z1771,Z1771⟩,⟨Z2856,(R Z7078 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z342 7),Z4458,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5447,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6763,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3326,Z7220,Z3326,Z3326⟩⟩,⟨⟨Z553,Z4771,Z553,Z553⟩,⟨Z1391,(R Z5638 u50 50),Z1391,Z1391⟩,⟨(R (R u43 (R Z2212 u41 41) 43) u59 59),(R Z6865 u108 108),(R (R u43 (R Z2212 u41 41) 43) u59 59),(R (R u43 (R Z2212 u41 41) 43) u59 59)⟩,⟨Z3591,(R Z7353 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R Z4937 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1595,(R Z5824 u50 50),Z1595,Z1595⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3861,(R Z7526 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4275 u26 26) u42 42),(R Z7747 u28 28),Z194⟩,⟨(R u84 Z948 84),(R Z5349 u26 26),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1829,(R u58 Z6589 58),Z1829,Z1829⟩,⟨Z2878,(R Z7118 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),Z4510,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5501 u60 60),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z6788,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3384,(R (R Z7253 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z594 u108 108),Z4799,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1437 84),Z5680,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2336,Z6893,Z2336,Z2336⟩,⟨Z3644,Z7383,Z3644,Z3644⟩⟩,⟨⟨Z773,(R Z4985 u50 50),Z773,Z773⟩,⟨(R u94 Z1634 94),(R (R Z5860 u50 50) u60 60),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2693 116),Z7003,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3976,(R Z7588 u28 28),Z3976,Z3976⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3994,Z7597,(R u1 Z5 1)⟩,⟨Z780,Z4994,Z780,Z780⟩,⟨(R u94 Z1643 94),(R Z5868 u60 60),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7012 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4306 u26 26) u60 60),(R Z7753 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5355 u26 26),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1843 u52 52),(R u58 Z6641 58),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7128 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4624,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z5511 u42 42),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z6798,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3413,Z7262,Z3413,Z3413⟩⟩,⟨⟨Z599,(R Z4811 u60 60),Z599,Z599⟩,⟨Z1447,Z5692,Z1447,Z1447⟩,⟨(R (R Z2346 u110 110) u125 125),Z6901,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3663,(R Z7392 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4059 u26 26),(R (R Z7648 u28 28) u108 108),(R u65 Z30 65)⟩,⟨Z804,(R Z5193 u26 26),Z804,Z804⟩,⟨(R u65 Z1703 65),(R u58 Z6081 58),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z7042,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z297,Z4367,(R Z7787 u108 108),Z297⟩,⟨Z1046,(R (R Z5397 u26 26) u50 50),Z1046,Z1046⟩,⟨Z1898,Z6720,Z1898,Z1898⟩,⟨(R u121 Z3055 121),(R Z7159 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z481,(R (R Z4686 u50 50) u60 60),Z481,Z481⟩,⟨(R u121 Z1274 121),(R (R Z5575 u50 50) u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2071,Z6822,Z2071,Z2071⟩,⟨Z3471,(R Z7297 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z652,Z4856,Z652,Z652⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5730 u60 60),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2449 u107 107),Z6925,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3741,(R Z7447 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4198,(R Z7692 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z5240,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,(R u58 Z6313 58),Z1757,Z1757⟩,⟨Z2827,Z7061,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z331 71),Z4419,(R Z7829 u108 108),(R u71 Z331 71)⟩,⟨Z1088,Z5424,Z1088,Z1088⟩,⟨Z1931,Z6748,Z1931,Z1931⟩,⟨(R (R Z3259 u125 125) u128 128),Z7193,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z525,Z4734,Z525,Z525⟩,⟨Z1372,(R Z5606 u60 60),Z1372,Z1372⟩,⟨(R Z2131 u107 107),Z6848,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3530,(R Z7333 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u94 Z695 94),(R Z4891 u50 50),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1580,(R Z5780 u42 42),Z1580,Z1580⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6952,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3809,(R Z7485 u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4248 u60 60),(R Z7734 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z5312 u60 60),Z909,Z909⟩,⟨Z1814,(R u58 Z6513 58),Z1814,Z1814⟩,⟨Z2864,Z7096,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z363 71),Z4467,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R (R Z5471 u42 42) u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z6770,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3351,Z7232,Z3351,Z3351⟩⟩,⟨⟨Z564,(R Z4782 u60 60),Z564,Z564⟩,⟨Z1424,(R Z5645 u60 60),Z1424,Z1424⟩,⟨Z2260,(R Z6874 u108 108),Z2260,Z2260⟩,⟨Z3610,(R Z7359 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4950 u26 26) u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1602,(R (R Z5841 u50 50) u60 60),Z1602,Z1602⟩,⟨(R u116 Z2590 116),Z6985,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3881,(R Z7535 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4002,Z7612,(R u1 Z17 1)⟩,⟨Z788,(R Z5006 u50 50),Z788,Z788⟩,⟨(R Z1657 u128 128),(R u58 Z5957 58),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2703 116),Z7019,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z247,Z4315,(R Z7762 u28 28),Z247⟩,⟨(R u84 Z1007 84),(R (R Z5361 u26 26) u60 60),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1856 116),(R u58 Z6661 58),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2923 116),(R Z7132 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4644 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),(R Z5519 u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,(R Z6802 u108 108),Z2042,Z2042⟩,⟨Z3425,Z7273,Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z4824 u60 60),Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),Z5699,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2404,Z6906,Z2404,Z2404⟩,⟨Z3672,Z7408,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4071,Z7655,(R u65 Z34 65)⟩,⟨Z808,(R Z5203 u26 26),Z808,Z808⟩,⟨(R (R Z1733 u42 42) u50 50),(R u58 Z6141 58),(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨(R (R Z2745 u49 49) u61 61),Z7046,(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4372,Z7797,(R u71 Z318 71)⟩,⟨Z1058,(R (R Z5405 u26 26) u50 50),Z1058,Z1058⟩,⟨Z1903,Z6726,Z1903,Z1903⟩,⟨(R u116 Z3106 116),(R Z7169 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z486,(R Z4703 u60 60),Z486,Z486⟩,⟨(R u121 Z1280 121),(R Z5582 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,Z6831,Z2076,Z2076⟩,⟨Z3491,Z7301,Z3491,Z3491⟩⟩,⟨⟨Z663,(R (R Z4866 u42 42) u60 60),Z663,Z663⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5750 u60 60),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2453 u107 107),Z6929,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3760,Z7453,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R Z7701 u108 108),(R u65 Z68 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5256 u60 60),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1761,(R u58 Z6337 58),Z1761,Z1761⟩,⟨Z2836,Z7070,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z335 7),Z4428,(R Z7843 u108 108),(R u7 Z335 7)⟩,⟨(R u94 Z1107 94),Z5431,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1951,(R Z6754 u28 28),Z1951,Z1951⟩,⟨Z3317,Z7199,Z3317,Z3317⟩⟩,⟨⟨(R Z544 u107 107),Z4743,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1381,(R Z5616 u42 42),Z1381,Z1381⟩,⟨(R (R Z2186 u108 108) u122 122),Z6853,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3547,Z7338,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R Z4899 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R (R Z5784 u42 42) u60 60),Z1584,Z1584⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6962,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3826,Z7505,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4255 u26 26),(R Z7738 u28 28),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5325 u26 26) u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,(R u58 (R Z6549 u28 28) 58),Z1818,Z1818⟩,⟨Z2869,(R Z7103 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z367 71),Z4484,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5491,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z6779,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3357,Z7241,Z3357,Z3357⟩⟩,⟨⟨Z577,(R Z4791 u26 26),Z577,Z577⟩,⟨(R u84 Z1428 84),(R Z5650 u60 60),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6884,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3616,(R Z7366 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z748 71),Z4954,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z5853 u50 50),Z1606,Z1606⟩,⟨Z2632,(R Z6992 u28 28),Z2632,Z2632⟩,⟨Z3885,(R Z7548 u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R Z7623 u108 108),(R u65 Z21 65)⟩,⟨Z795,(R (R Z5019 u42 42) u60 60),Z795,Z795⟩,⟨(R u1 Z1672 1),(R (R u58 Z6013 58) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7028,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z269,Z4320,Z7771,Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5371 u26 26) u60 60),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1866 u108 108),(R (R u58 Z6689 58) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2957 121),Z7145,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4654,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1224,(R Z5540 u60 60),Z1224,Z1224⟩,⟨Z2057,Z6810,Z2057,Z2057⟩,⟨Z3443,(R Z7283 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z638,(R Z4836 u60 60),Z638,Z638⟩,⟨(R u94 Z1481 94),(R Z5703 u60 60),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2429,(R Z6913 u108 108),Z2429,Z2429⟩,⟨Z3721,Z7431,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,Z7668,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z5209,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R u58 Z6189 58),Z1746,Z1746⟩,⟨Z2764,Z7050,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z322 71),Z4402,Z7802,(R u71 Z322 71)⟩,⟨Z1072,(R (R Z5410 u26 26) u60 60),Z1072,Z1072⟩,⟨Z1914,Z6733,Z1914,Z1914⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z7179,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z490,(R Z4716 u60 60),Z490,Z490⟩,⟨(R u94 Z1320 94),(R Z5588 u42 42),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2080,(R Z6839 u28 28),Z2080,Z2080⟩,⟨Z3503,Z7320,Z3503,Z3503⟩⟩,⟨⟨Z679,Z4882,Z679,Z679⟩,⟨Z1553,(R (R Z5768 u42 42) u50 50),Z1553,Z1553⟩,⟨Z2463,(R Z6936 u28 28),Z2463,Z2463⟩,⟨Z3764,Z7460,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z87,(R Z4214 u42 42),Z7713,Z87⟩,⟨(R u84 Z894 84),(R Z5290 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1765,(R (R u58 Z6433 58) u108 108),Z1765,Z1765⟩,⟨Z2853,Z7074,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z339 7),Z4443,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1119 94),Z5438,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6759,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3321,(R Z7205 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z548,(R Z4749 u60 60),Z548,Z548⟩,⟨Z1388,Z5633,Z1388,Z1388⟩,⟨(R u43 Z2196 43),(R Z6859 u108 108),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3574,Z7347,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),Z4925,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,Z5820,Z1589,Z1589⟩,⟨(R u121 Z2542 121),(R Z6972 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3830,(R Z7522 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4267 u26 26),(R Z7743 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z944 84),(R (R Z5342 u26 26) u42 42),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1823,(R u58 Z6577 58),Z1823,Z1823⟩,⟨Z2875,Z7110,Z2875,Z2875⟩⟩,⟨⟨Z386,Z4500,Z386,Z386⟩,⟨(R u71 Z1169 71),(R Z5496 u50 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z6785,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3376,(R Z7249 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z586,(R Z4796 u26 26),Z586,Z586⟩,⟨(R u84 Z1434 84),(R Z5665 u42 42),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2321 u41 41) u61 61),Z6890,(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,⟨Z3620,Z7378,Z3620,Z3620⟩⟩,⟨⟨Z762,Z4967,Z762,Z762⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5857 u50 50),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R (R Z6997 u28 28) u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3915,Z7579,Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4042 u60 60),(R Z7639 u108 108),(R u65 Z26 65)⟩,⟨Z800,Z5041,Z800,Z800⟩,⟨(R u65 Z1695 65),(R u58 Z6037 58),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7037,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z292,Z4350,(R Z7778 u108 108),Z292⟩,⟨Z1023,(R (R (R Z5380 u26 26) u42 42) u60 60),Z1023,Z1023⟩,⟨Z1879,Z6715,Z1879,Z1879⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7152,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z473,Z4671,Z473,Z473⟩,⟨Z1232,(R Z5564 u60 60),Z1232,Z1232⟩,⟨Z2064,Z6818,Z2064,Z2064⟩,⟨Z3452,Z7291,Z3452,Z3452⟩⟩,⟨⟨Z647,(R Z4843 u50 50),Z647,Z647⟩,⟨(R Z1499 u125 125),(R Z5707 u60 60),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2437,Z6921,Z2437,Z2437⟩,⟨Z3735,Z7443,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4120,(R Z7688 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z5221,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,(R u58 Z6265 58),Z1752,Z1752⟩,⟨(R (R Z2770 u118 118) u125 125),Z7057,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4411,(R Z7819 u108 108),(R u71 Z327 71)⟩,⟨Z1076,(R Z5416 u26 26),Z1076,Z1076⟩,⟨Z1922,Z6740,Z1922,Z1922⟩,⟨Z3255,Z7188,Z3255,Z3255⟩⟩,⟨⟨(R u43 Z503 43),(R Z4724 u60 60),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1338 u122 122),Z5594,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2117 121),(R Z6843 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3519,Z7327,Z3519,Z3519⟩⟩,⟨⟨(R u94 Z686 94),(R Z4887 u60 60),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1566,(R (R Z5776 u42 42) u50 50),Z1566,Z1566⟩,⟨(R (R Z2478 u46 46) u64 64),Z6940,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3801,(R Z7470 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,(R Z7723 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),Z5304,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u43 Z1773 43),(R u58 Z6473 58),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2859,Z7081,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z343 7),Z4459,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z5448 u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z6764,Z1977,Z1977⟩,⟨Z3333,(R Z7223 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z555,(R Z4774 u42 42),Z555,Z555⟩,⟨Z1392,(R Z5640 u50 50),Z1392,Z1392⟩,⟨(R (R u43 (R Z2213 u41 41) 43) u59 59),Z6866,(R (R u43 (R Z2213 u41 41) 43) u59 59),(R (R u43 (R Z2213 u41 41) 43) u59 59)⟩,⟨Z3594,(R Z7354 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),(R Z4939 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R (R Z5826 u50 50) u60 60),Z1597,Z1597⟩,⟨(R u121 Z2550 121),(R Z6978 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3866,(R (R Z7527 u28 28) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4283 u26 26),(R Z7748 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5350 u26 26) u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,(R u58 Z6597 58),Z1831,Z1831⟩,⟨Z2888,Z7120,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z398 1),(R Z4548 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5502,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R Z6789 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3385,(R Z7254 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z595 u108 108),Z4800,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1438 84),(R Z5681 u50 50),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2339,Z6894,Z2339,Z2339⟩,⟨Z3645,(R Z7384 u108 108),Z3645,Z3645⟩⟩,⟨⟨Z774,Z4986,Z774,Z774⟩,⟨(R u94 Z1635 94),(R Z5861 u50 50),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 Z2694 116),Z7004,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3982,(R Z7590 u28 28),Z3982,Z3982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3995,(R Z7601 u108 108),(R u1 Z6 1)⟩,⟨Z782,(R Z4996 u50 50),Z782,Z782⟩,⟨(R u94 Z1644 94),(R Z5869 u60 60),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2700 116),Z7016,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4307 u26 26) u60 60),(R (R Z7755 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5357 u26 26) u50 50),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1845,(R u58 Z6649 58),Z1845,Z1845⟩,⟨(R u116 Z2910 116),(R Z7129 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4636,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5514,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2030,Z6799,Z2030,Z2030⟩,⟨Z3415,Z7265,Z3415,Z3415⟩⟩,⟨⟨Z609,Z4812,Z609,Z609⟩,⟨Z1461,(R Z5695 u50 50),Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z6902,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3665,Z7396,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4060 u26 26),(R Z7651 u28 28),(R u65 Z31 65)⟩,⟨Z805,(R Z5196 u26 26),Z805,Z805⟩,⟨(R u65 Z1704 65),(R (R u58 Z6085 58) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z7043 u28 28),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4368,Z7788,Z298⟩,⟨Z1049,(R (R Z5401 u26 26) u60 60),Z1049,Z1049⟩,⟨Z1899,Z6723,Z1899,Z1899⟩,⟨(R u121 Z3057 121),Z7162,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z482,(R (R Z4688 u50 50) u60 60),Z482,Z482⟩,⟨(R u121 Z1276 121),(R Z5576 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2072,(R Z6825 u108 108),Z2072,Z2072⟩,⟨Z3472,Z7298,Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z4857 u60 60),Z653,Z653⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5736 u60 60),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R Z2450 u107 107),Z6926,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3756,(R Z7448 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4199,(R (R Z7693 u28 28) u108 108),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z5245 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R u58 Z6321 58),Z1758,Z1758⟩,⟨Z2830,(R Z7064 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z332 71),Z4420,Z7831,(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5425 u50 50),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6749,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7194,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z540,(R Z4735 u26 26),Z540,Z540⟩,⟨Z1373,(R (R Z5611 u42 42) u50 50),Z1373,Z1373⟩,⟨Z2171,Z6849,Z2171,Z2171⟩,⟨Z3531,Z7334,Z3531,Z3531⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4892 u50 50) u60 60),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1581,(R (R Z5781 u42 42) u60 60),Z1581,Z1581⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6955 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3823,Z7494,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4250,(R Z7735 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R (R Z5321 u26 26) u50 50),Z910,Z910⟩,⟨(R Z1815 u107 107),(R (R u58 Z6517 58) u108 108),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2865,(R Z7097 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z364 71),Z4468,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z5472 u42 42),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z6772,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3352,(R Z7234 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z573,(R Z4787 u26 26),Z573,Z573⟩,⟨(R u84 Z1425 84),Z5646,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6875,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3613,Z7362,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z742 71),(R Z4951 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1603,(R Z5850 u60 60),Z1603,Z1603⟩,⟨(R u116 Z2602 116),Z6987,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3882,Z7539,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4010 u42 42),Z7613,(R u1 Z18 1)⟩,⟨Z790,Z5007,Z790,Z790⟩,⟨Z1659,(R u58 Z5981 58),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7021,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z262,Z4316,(R (R Z7763 u28 28) u108 108),Z262⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5367 u26 26) u50 50),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1857,(R (R u58 Z6673 58) u108 108),Z1857,Z1857⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7133 u28 28) u108 108),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4647,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),(R Z5526 u50 50),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2044,Z6806,Z2044,Z2044⟩,⟨Z3427,(R Z7274 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z629,Z4825,Z629,Z629⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z5700 u60 60),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R u43 Z2407 43),(R Z6907 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3675,(R Z7419 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z35,Z4072,Z7659,Z35⟩,⟨Z809,(R (R Z5206 u26 26) u60 60),Z809,Z809⟩,⟨Z1740,(R (R u58 Z6153 58) u108 108),Z1740,Z1740⟩,⟨Z2757,Z7047,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z319 71),Z4376,Z7798,(R u71 Z319 71)⟩,⟨Z1062,(R (R (R Z5406 u26 26) u50 50) u60 60),Z1062,Z1062⟩,⟨Z1905,(R Z6727 u108 108),Z1905,Z1905⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7173,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z487,(R Z4704 u60 60),Z487,Z487⟩,⟨Z1282,(R Z5584 u60 60),Z1282,Z1282⟩,⟨Z2077,Z6832,Z2077,Z2077⟩,⟨Z3498,(R Z7303 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4876,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5752 u60 60),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2454,Z6931,Z2454,Z2454⟩,⟨Z3761,Z7456,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4204,Z7705,(R u65 Z69 65)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z5266 u60 60),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1762,(R u58 Z6373 58),Z1762,Z1762⟩,⟨Z2848,Z7071,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),(R Z4430 u42 42),(R Z7845 u108 108),(R u7 Z336 7)⟩,⟨(R u94 Z1110 94),(R Z5433 u42 42),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1954,Z6755,Z1954,Z1954⟩,⟨Z3318,Z7201,Z3318,Z3318⟩⟩,⟨⟨(R Z545 u107 107),(R Z4745 u50 50),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,Z5627,Z1384,Z1384⟩,⟨(R (R Z2187 u110 110) u122 122),Z6855,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3548,Z7340,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z713 7),(R Z4901 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,(R Z5785 u42 42),Z1585,Z1585⟩,⟨(R u121 Z2535 121),Z6964,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3827,(R Z7508 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4259 u26 26),(R Z7740 u28 28),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),(R (R Z5334 u26 26) u50 50),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,(R (R u58 (R Z6553 u28 28) 58) u108 108),Z1819,Z1819⟩,⟨Z2872,Z7106,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z368 71),Z4486,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R Z5492 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z6782,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3372,(R Z7244 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z578,(R Z4792 u26 26),Z578,Z578⟩,⟨(R u84 Z1429 84),(R Z5652 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z6886,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3617,Z7370,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z749 71),(R Z4964 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R Z5854 u50 50),Z1614,Z1614⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R Z6994 u28 28),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3886,(R Z7557 u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4024,(R Z7627 u108 108),(R u65 Z22 65)⟩,⟨Z796,(R Z5036 u50 50),Z796,Z796⟩,⟨(R u65 Z1689 65),(R u58 Z6017 58),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2709 116),(R Z7031 u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z270,Z4322,(R Z7772 u108 108),Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5375 u26 26) u42 42),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1871,(R u58 Z6705 58),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z7146,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4659,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1225 84),(R (R Z5545 u42 42) u50 50),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2058,Z6811,Z2058,Z2058⟩,⟨Z3445,Z7284,Z3445,Z3445⟩⟩,⟨⟨Z641,Z4837,Z641,Z641⟩,⟨Z1485,Z5704,Z1485,Z1485⟩,⟨Z2430,Z6916,Z2430,Z2430⟩,⟨Z3727,Z7437,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4108,(R Z7669 u108 108),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z5216 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,(R u58 Z6209 58),Z1749,Z1749⟩,⟨(R (R Z2766 u118 118) u125 125),Z7052,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4404,(R Z7808 u108 108),(R u71 Z324 71)⟩,⟨Z1073,(R Z5411 u26 26),Z1073,Z1073⟩,⟨Z1919,Z6737,Z1919,Z1919⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7181,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4719,Z491,Z491⟩,⟨(R u94 Z1326 94),Z5590,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2081,(R Z6840 u28 28),Z2081,Z2081⟩,⟨Z3505,Z7321,Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z4883 u50 50),Z680,Z680⟩,⟨Z1554,(R (R Z5772 u42 42) u60 60),Z1554,Z1554⟩,⟨Z2472,Z6937,Z2472,Z2472⟩,⟨Z3786,Z7461,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z88,Z4223,(R Z7714 u108 108),Z88⟩,⟨Z897,(R Z5296 u60 60),Z897,Z897⟩,⟨(R u43 Z1767 43),(R u58 Z6457 58),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2854,Z7075,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z340 7),Z4454,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),Z5440,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6760 u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3323,Z7208,Z3323,Z3323⟩⟩,⟨⟨Z550,Z4750,Z550,Z550⟩,⟨Z1389,(R Z5636 u60 60),Z1389,Z1389⟩,⟨(R u43 Z2198 43),Z6862,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3575,(R Z7349 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),Z4930,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1592,(R Z5821 u60 60),Z1592,Z1592⟩,⟨(R u121 Z2544 121),Z6973,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3832,(R Z7523 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4271 u26 26),(R (R Z7744 u28 28) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),(R (R Z5346 u26 26) u50 50),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1825,(R u58 Z6581 58),Z1825,Z1825⟩,⟨Z2876,Z7111,Z2876,Z2876⟩⟩,⟨⟨Z387,Z4502,Z387,Z387⟩,⟨(R u71 Z1171 71),(R (R Z5497 u50 50) u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z6786,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3378,(R Z7250 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z589,(R (R Z4797 u26 26) u60 60),Z589,Z589⟩,⟨(R u84 Z1435 84),(R (R Z5666 u42 42) u50 50),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2332,(R Z6891 u28 28),Z2332,Z2332⟩,⟨Z3635,(R Z7379 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z770,(R Z4977 u60 60),Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5858 u50 50) u60 60),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z7001,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3947,Z7581,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4044 u60 60),(R Z7643 u28 28),(R u65 Z27 65)⟩,⟨Z801,(R (R Z5045 u50 50) u60 60),Z801,Z801⟩,⟨(R u65 Z1698 65),(R u58 Z6041 58),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2713 116),Z7038,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z294,Z4356,Z7779,Z294⟩,⟨Z1024,(R (R Z5391 u26 26) u50 50),Z1024,Z1024⟩,⟨Z1893,Z6716,Z1893,Z1893⟩,⟨(R u121 Z3045 121),Z7153,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z476,Z4672,Z476,Z476⟩,⟨(R u121 Z1265 121),(R Z5566 u50 50),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2067,(R Z6819 u28 28),Z2067,Z2067⟩,⟨Z3458,Z7293,Z3458,Z3458⟩⟩,⟨⟨Z649,(R Z4847 u60 60),Z649,Z649⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5711 u42 42) u50 50),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2441,(R Z6922 u28 28),Z2441,Z2441⟩,⟨Z3737,(R Z7444 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4190 u26 26),(R Z7689 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z5222,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,(R u58 Z6273 58),Z1753,Z1753⟩,⟨(R Z2771 u125 125),(R Z7058 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4412,(R Z7823 u108 108),(R u71 Z328 71)⟩,⟨Z1077,(R (R Z5417 u26 26) u60 60),Z1077,Z1077⟩,⟨Z1923,Z6741,Z1923,Z1923⟩,⟨Z3256,Z7190,Z3256,Z3256⟩⟩,⟨⟨(R u43 Z512 43),Z4726,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1341,(R Z5596 u60 60),Z1341,Z1341⟩,⟨(R u121 Z2119 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3521,(R Z7328 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z689,Z4888,Z689,Z689⟩,⟨Z1569,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1569,Z1569⟩,⟨(R Z2479 u64 64),(R Z6942 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3803,Z7473,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4238,(R Z7727 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R Z5305 u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u43 Z1779 43),(R (R u58 Z6477 58) u108 108),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2860,(R Z7085 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z344 7),(R Z4462 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5453,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z6767,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3335,Z7227,Z3335,Z3335⟩⟩,⟨⟨Z557,Z4777,Z557,Z557⟩,⟨Z1393,(R (R Z5641 u50 50) u60 60),Z1393,Z1393⟩,⟨(R u43 Z2247 43),Z6868,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3595,(R Z7355 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),(R Z4945 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1598,(R Z5835 u60 60),Z1598,Z1598⟩,⟨(R u121 Z2551 121),Z6979,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3868,(R Z7530 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4291 u26 26) u50 50),(R Z7749 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,(R Z5351 u26 26),Z969,Z969⟩,⟨Z1833,(R u58 Z6625 58),Z1833,Z1833⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7122,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4578 u42 42),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5506 u60 60),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6792,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3386,(R Z7256 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z596 u108 108),Z4806,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1439,Z5686,Z1439,Z1439⟩,⟨(R (R Z2342 u110 110) u125 125),Z6895,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3649,Z7385,Z3649,Z3649⟩⟩,⟨⟨Z777,(R Z4989 u60 60),Z777,Z777⟩,⟨Z1637,(R (R Z5862 u50 50) u60 60),Z1637,Z1637⟩,⟨(R u116 Z2695 116),(R Z7005 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R Z3988 u26 26),(R Z7592 u28 28),(R Z3988 u26 26),(R Z3988 u26 26)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31838 ok31838)
