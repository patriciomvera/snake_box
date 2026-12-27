import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s30922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 106113677893777) (lf 125358554054740) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 134702523875376) (lf 106115288670369) (lf 106115288670369)) (node (lf 16577798375) (lf 8781505956480817807402) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 954863182198259723) (lf 1155085) (lf 1155085)) (node (lf 15637880999) (lf 8486457137089800208438) (lf 15637880999) (lf 15637880999)) (node (lf 121509793849541) (lf 828759097586614280) (lf 121509793849541) (lf 121509793849541)) (lf 2023543)) (node (node (lf 12013723795) (lf 981883680853491736) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 981901280690258004) (lf 12953460911) (lf 12953460911)) (node (lf 14295916693) (lf 6493929535256949604372) (lf 14295916693) (lf 14295916693)) (lf 3285391)) (node (node (lf 10477894764999764770828) (lf 6715425576528734748700) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1116998273120780468) (lf 139654620758136) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105784551419033653416149022) (lf 855785094336987158) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309873))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 16644407416) (lf 12013838499) (lf 12013838499)) (node (lf 1663171) (lf 1103512763743715396) (lf 1663171) (lf 1663171)) (node (lf 136904835916005) (lf 1071967774337515594) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 1671179) (lf 647185) (lf 647185)) (node (lf 1044936280432230536) (lf 139650191573046) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6375989323) (lf 8781559980984648679432) (lf 6375989323) (lf 6375989323)) (lf 17114783927)) (node (node (lf 117110136283269) (lf 116553870278680) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 1144037464345657440) (lf 12282388627) (lf 12282388627)) (node (lf 1761431) (lf 8560009907512451268628) (lf 1761431) (lf 1761431)) (lf 3293453)) (node (node (lf 103914654638229) (lf 105563585773596) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548469) (lf 1103464381473275916) (lf 1548469) (lf 1548469)) (node (lf 8265145767599913156766) (lf 6494001596149522546714) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 810733698323546123) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 7896161325630509187124) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964839618) (lf 5534689829625983565832) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1144045712428351662)) (node (node (lf 927837191354318986) (lf 1144037459110920203) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 846773498580123812) (lf 8486511185782886891584) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6510223433) (lf 7674512144379207122956) (lf 6510223433) (lf 6510223433)) (lf 2105565)) (node (node (lf 84023517546408279781031942) (lf 1035944469373550616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 8265123247394833252438) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 855785094202769428) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522841)) (node (node (lf 6375612447) (lf 8265123215508996046876) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719070564040734) (lf 1103473178237517846) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 141302345490593) (lf 7674593220167616217120) (lf 141302345490593) (lf 141302345490593)) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 117659287601163) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 1117018063994028084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 6051225685288554807304) (lf 57729259970569) (lf 57729259970569)) (lf 811059)) (node (node (lf 10805715081) (lf 10469212184) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 1008923970718318664) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 7231844329804901122060) (lf 14430150867) (lf 14430150867)) (lf 1153061708850118878)) (node (node (lf 10404098780955983101962) (lf 1144037459110920216) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135801968320663) (lf 139652607492186) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 8781695095570539806740) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 14966841503) (lf 12081004596) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1103478676735262756) (lf 1581121) (lf 1581121)) (node (lf 128108474425541) (lf 1071957877390688292) (lf 128108474425541) (lf 128108474425541)) (lf 3244383)))) (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 14362706006) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602264933595545776) (lf 1103509463866605616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526567) (lf 1044936280431722544) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1206980094371930122) (lf 12214951990) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 15637815461) (lf 8486466144289054965814) (lf 15637815461) (lf 15637815461)) (node (lf 114912724033677) (lf 882806691161735176) (lf 114912724033677) (lf 114912724033677)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 1116991671687872536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 1008923977966157910) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 5903651739295679725588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3482023)) (node (node (lf 1279038238836817932) (lf 1026919681556381724) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685041819) (lf 1103469878763061256) (lf 12685041819) (lf 12685041819)) (node (lf 123710025195735) (lf 1044936278686892054) (lf 123710025195735) (lf 123710025195735)) (lf 3506485))) (node (node (node (lf 1597603) (lf 85771235328024) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 8043600170231632674868) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1103512764549021776) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093924) (lf 1044957171689521246) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647215) (lf 981901273039798283) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 1144019866924679232) (lf 11745468587) (lf 11745468587)) (node (lf 1712335) (lf 8781695088973470040072) (lf 1712335) (lf 1712335)) (lf 2039929)) (node (node (lf 954862087049461892) (lf 589848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 29140480991253) (lf 17047322750) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101255893) (lf 8560027921910960783380) (lf 15101255893) (lf 15101255893)) (lf 3244303)) (node (node (lf 103914386137229) (lf 1008918477186793500) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 1103509461450686476) (lf 12953559213) (lf 12953559213)) (node (lf 9371950412022486253726) (lf 6494019610548032061466) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3359043))) (node (node (node (lf 13221568645) (lf 954848888546885643) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 116560312827956) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276964839556) (lf 828743704423596040) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 909361)) (node (node (lf 3288473613) (lf 16643981319) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580074636) (lf 1117018064799334464) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085573325) (lf 7453160222693544607756) (lf 123709085573325) (lf 123709085573325)) (lf 1810621)) (node (node (lf 117658348609682) (lf 981902372551442456) (lf 117658348609682) (lf 117658348609682)) (node (lf 101717107957927) (lf 9371954913417183887446) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 1044936278552674324) (lf 122610379350171) (lf 122610379350171)) (lf 3277083)) (node (node (lf 4228112407) (lf 8486511165991677591580) (lf 4228112407) (lf 4228112407)) (node (lf 17114341567) (lf 1103496267982045206) (lf 17114341567) (lf 17114341567)) (node (lf 17248821457) (lf 936849888300892192) (lf 17248821457) (lf 17248821457)) (lf 3490133))) (node (node (node (lf 9740205143286557491204) (lf 1409035) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 139650057355316) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500754599946) (lf 828747002958528520) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007219)) (node (node (lf 14027071633) (lf 105564659515416) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 14630469704) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 7453232280287582666764) (lf 14698602707) (lf 14698602707)) (lf 1148553160883421374)) (node (node (lf 120407194837147) (lf 139653278580760) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 1144039664711090272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 828750302432985110) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 35736342732825) (lf 125356540788790) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 1103503965503078436) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099005867797004484) (lf 8781442903887011250214) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 1008911880453062800) (lf 1035947772606201946) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602263833815416992) (lf 134704134553680) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040911015) (lf 936853188446388286) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 1008911876090232843) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589961) (lf 119858981978166) (lf 12416589961) (lf 12416589961)) (node (lf 936861435992506508) (lf 1044936277747367944) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986798679)) (node (node (lf 46732801155093) (lf 12214255640) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 1144031966787518550) (lf 3557187619) (lf 3557187619)) (node (lf 1540295949585891350) (lf 8559982885914686996500) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3211529)) (node (node (lf 103914654638235) (lf 9371756723147742019612) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819194011) (lf 134702523547656) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862863) (lf 7674755344256643710998) (lf 140202833862863) (lf 140202833862863)) (lf 3522871))) (node (node (node (lf 1409359877) (lf 13690404875) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1026926280236859444) (lf 1351717) (lf 1351717)) (node (lf 1459212463588810756) (lf 5534653800828964536328) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8523735087) (lf 8560199085085080240196) (lf 8523735087) (lf 8523735087))) (node (node (lf 1433745) (lf 1008923970718318603) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 8043744292016778559552) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 6051198665889813790732) (lf 14966972619) (lf 14966972619)) (lf 25233924200)) (node (node (lf 47830433718291) (lf 123158993305624) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347742228) (lf 119860995244116) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354475983060) (lf 7674611227969055965204) (lf 136354475983060) (lf 136354475983060)) (lf 3162391)) (node (node (lf 8117414157133615939732) (lf 1026937273742688284) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 1103478675661520916) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818464) (lf 8560081968405024210970) (lf 193520556818464) (lf 193520556818464)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 1008892084880637963) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 117659824472116) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909071) (lf 6051207670890045292552) (lf 15503909071) (lf 15503909071)) (lf 860241)) (node (node (lf 5435957257) (lf 94568469200920) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 139650862661696) (lf 4228259887) (lf 4228259887)) (node (lf 114912791199888) (lf 6272586616372495335436) (lf 114912791199888) (lf 114912791199888)) (lf 1720444884563640414)) (node (node (lf 18143619768341) (lf 1008926169741606936) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505339063) (lf 136353804124246) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253867210) (lf 7674728321559367811092) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391773)) (node (node (lf 10805829783) (lf 1117018062383415324) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 1103472079396962336) (lf 12819292335) (lf 12819292335)) (node (lf 9445746397716005126304) (lf 8560145022098342395936) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424599))) (node (node (node (lf 106507) (lf 112162266054667) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 954875283403079734) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 6493974564656153624584) (lf 120410416455883) (lf 120410416455883)) (lf 1859795)) (node (node (lf 1543675923) (lf 123156845821976) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1867848) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 936849886958714892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249018081)) (node (node (lf 14698143899) (lf 810742501396086812) (lf 14698143899) (lf 14698143899)) (node (lf 12416639157) (lf 15436906598) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 6494001593950499291158) (lf 53332690034775) (lf 53332690034775)) (lf 3162411)) (node (node (lf 53330676293657) (lf 125357211877440) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389105) (lf 134702523793446) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099005867796758692) (lf 936849888703545382) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1867948) (lf 2886000675) (lf 2886000675)) (node (lf 1614019) (lf 1103509464806129726) (lf 1614019) (lf 1614019)) (node (lf 8121032807) (lf 999906881764573252) (lf 8121032807) (lf 8121032807))) (node (node (lf 6346382602072256233604) (lf 589835) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 828759099600830600) (lf 15302311990) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695823) (lf 8191237149027105013768) (lf 1695823) (lf 1695823)) (lf 16712130775)) (node (node (lf 117110136283283) (lf 125357210992664) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1117012568046501978) (lf 12148170915) (lf 12148170915)) (node (lf 1827031) (lf 828750302298767380) (lf 1827031) (lf 1827031)) (lf 3178765)) (node (node (lf 121506572230805) (lf 100066027552796) (lf 121506572230805) (lf 121506572230805)) (node (lf 104466222497946) (lf 1103503963624030216) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610245099679) (lf 8781695096670051434518) (lf 122610245099679) (lf 122610245099679)) (lf 3309887))) (node (node (node (lf 2483134469) (lf 119852807421963) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 12080185396) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 6493884492663606050824) (lf 125908377247941) (lf 125908377247941)) (node (lf 139654017630414) (lf 8560226109981379395658) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1695883) (lf 1144034160575987723) (lf 1695883) (lf 1695883)) (node (lf 103915728511141) (lf 1026940574693539904) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 828743704692031500) (lf 16040845519) (lf 16040845519)) (lf 17249018041)) (node (node (lf 47832446984211) (lf 139651667968024) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 1144039663905783892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644833492) (lf 7453277320681902964756) (lf 16644833492) (lf 16644833492)) (lf 3293463)) (node (node (lf 1302559) (lf 9371900838335818137628) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 1103503964429336596) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321425) (lf 8560172040397571784730) (lf 15101321425) (lf 15101321425)) (lf 3342667))) (node (node (node (lf 188423) (lf 98967589650443) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 1026943872423166004) (lf 56628540203047) (lf 56628540203047)) (node (lf 15436792014) (lf 828744803935240200) (lf 15436792014) (lf 15436792014)) (lf 1657385142991847472)) (node (node (lf 9731940489) (lf 954848888546885656) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 1671240) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 7453178237092054122508) (lf 1728595) (lf 1728595)) (lf 141304358887615)) (node (node (lf 1261025489527685140) (lf 1144034160575987736) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015642841255) (lf 1117018066544164954) (lf 105015642841255) (lf 105015642841255)) (node (lf 999919527894007962) (lf 8191291198819703324692) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785)) (node (node (lf 12819095707) (lf 139648446742556) (lf 12819095707) (lf 12819095707)) (node (lf 17114325151) (lf 1103496268653133856) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 828753601907441700) (lf 15369789603) (lf 15369789603)) (lf 3440987))) (node (node (node (lf 1155211) (lf 981883680853491723) (lf 1155211) (lf 1155211)) (node (lf 12416589991) (lf 1117004869988712502) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300426) (lf 8560009900915381501960) (lf 981897982156300426) (lf 981897982156300426)) (lf 2040053)) (node (node (lf 10403094675) (lf 139649520484376) (lf 10403094675) (lf 10403094675)) (node (lf 4362477615) (lf 16643981384) (lf 4362477615) (lf 4362477615)) (node (lf 1531270608053633044) (lf 7674755338759085572108) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162371)) (node (node (lf 18143888236565) (lf 981879287236476956) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 17047519358) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 6494019608349008805910) (lf 69825498701855) (lf 69825498701855)) (lf 3178801)) (node (node (lf 87046201075363972919787536) (lf 136350985551944) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744817) (lf 1103509463195516966) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257891) (lf 8781532975879558823974) (lf 15638257891) (lf 15638257891)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 14228488276) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197695649) (lf 1103489672657010736) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805324288167) (lf 8560289142783976652842) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9887580933094851559428) (lf 963870381587218443) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637733513) (lf 116560447045686) (lf 15637733513) (lf 15637733513)) (node (lf 112713566560397) (lf 7231916385199915925512) (lf 112713566560397) (lf 112713566560397)) (lf 8523817079)) (node (node (lf 14161207443) (lf 125356405587992) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 14228750420) (lf 12953460909) (lf 12953460909)) (node (lf 14832804037) (lf 828744804740546580) (lf 14832804037) (lf 14832804037)) (lf 3293443)) (node (node (lf 10477894764999764770828) (lf 7084360458003596869660) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819341491) (lf 1103458883646619656) (lf 12819341491) (lf 12819341491)) (node (lf 105785658228184424664121374) (lf 882806692101259286) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375413))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 17047060606) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 1103509465611436106) (lf 1728707) (lf 1728707)) (node (lf 15638257893) (lf 999913478834339920) (lf 15638257893) (lf 15638257893))) (node (node (lf 385035) (lf 139651667968011) (lf 385035) (lf 385035)) (node (lf 1044936280432214152) (lf 112163071524928) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7449731147) (lf 8191291192222633558024) (lf 7449731147) (lf 7449731147)) (lf 16577781975)) (node (node (lf 810733704834072708) (lf 119852807815192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466531) (lf 1867980) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 8781370836397368541204) (lf 14967038163) (lf 14967038163)) (lf 3326221)) (node (node (lf 121506840682645) (lf 954848888547246108) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548461) (lf 1103472078054785036) (lf 1548461) (lf 1548461)) (node (lf 9371954918371161194654) (lf 828753601236353050) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 810733704162213916) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 8043735278220454035508) (lf 11611185285) (lf 11611185285)) (node (lf 954875284410613892) (lf 5682263782215928414216) (lf 954875284410613892) (lf 954875284410613892)) (lf 1144045712428351662)) (node (node (lf 1187857) (lf 1867787) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 123158187999296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750363153) (lf 8191020978444014092300) (lf 53331750363153) (lf 53331750363153)) (lf 2105533)) (node (node (lf 118209782145171) (lf 14227767320) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 1026940576169934934) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 882806691967041556) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162395)) (node (node (lf 2080595991) (lf 1026940572277620764) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 1103478675795738646) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 8560036935707285307424) (lf 15101305041) (lf 15101305041)) (lf 3375445))) (node (node (node (lf 9739988966106397196292) (lf 119858311290970) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 1144039661758300212) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874249) (lf 6125012661583527231496) (lf 57729796874249) (lf 57729796874249)) (lf 679987)) (node (node (lf 11879456905) (lf 1116978477548142616) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 14362001480) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 7453205258689818394636) (lf 14698586323) (lf 14698586323)) (lf 1153061708850118846)) (node (node (lf 85232590831888008332066826) (lf 126459138850840) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 1035953273654001760) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 6493947550754970746902) (lf 15101305045) (lf 15101305045)) (lf 3227941)) (node (node (lf 8191210140627843104918) (lf 1144013272942362676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356162593) (lf 134702523777060) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474425509) (lf 8781532974780047196196) (lf 128108474425509) (lf 128108474425509)) (lf 3277151)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 1008894837821505680) (lf 1144031964640034902) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9445602264933595545760) (lf 1103512762401538096) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007335) (lf 1071957878195994672) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293082253) (lf 954868679756480523) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416491657) (lf 9371909859828724056118) (lf 12416491657) (lf 12416491657)) (node (lf 121510062301325) (lf 909828288926007304) (lf 121510062301325) (lf 121510062301325)) (lf 8523800679)) (node (node (lf 1220629) (lf 1144013269854748696) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 125358688534614) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 828747003763834900) (lf 1761367) (lf 1761367)) (lf 3514795)) (node (node (lf 1279039888305586188) (lf 8486313007608072929308) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684976283) (lf 1103472077786349576) (lf 12684976283) (lf 12684976283)) (node (lf 123710025195727) (lf 1071957876451164182) (lf 123710025195727) (lf 123710025195727)) (lf 3522869))) (node (node (node (lf 873787397950750852) (lf 11542921227) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12013887651) (lf 8486322028001467220020) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1103509466953613406) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1071978769453793374) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 125358017347648) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 5534689831825006821388) (lf 14966989007) (lf 14966989007)) (lf 206716307161192)) (node (node (lf 7822230220957683957892) (lf 116561923440664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 169328347856932) (lf 8043744303011894837332) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711868629) (lf 828753600833699860) (lf 16711868629) (lf 16711868629)) (lf 3260687)) (node (node (lf 121506572181645) (lf 125358017052700) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 1103512759985618956) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 7674611231267590848538) (lf 1843297) (lf 1843297)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 954848892238331932) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 9150539922645040398388) (lf 15369281669) (lf 15369281669)) (node (lf 14430101699) (lf 7231790284410349322248) (lf 14430101699) (lf 14430101699)) (lf 7449944145)) (node (node (lf 5435957261) (lf 16643981323) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 1144039662563606592) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 7674521151578461880332) (lf 123709085556881) (lf 123709085556881)) (lf 140753864720572)) (node (node (lf 117659959222418) (lf 1008923970718318616) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107957911) (lf 15302574166) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 1071957876316946452) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 6375596055) (lf 123155772080156) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117047) (lf 1103503964563554326) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101206689) (lf 999900283084193824) (lf 15101206689) (lf 15101206689)) (lf 3539285))) (node (node (node (lf 9740205143287027277830) (lf 1409163) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 8043645207327418089526) (lf 15503646887) (lf 15503646887)) (node (lf 1486230763019452426) (lf 7231817306008113594376) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2023651)) (node (node (lf 14027202705) (lf 13691617304) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1144034160575987784) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 7453250294686092181516) (lf 14430134467) (lf 14430134467)) (lf 17249067257)) (node (node (lf 10537361555) (lf 15435874328) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 126458870415456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 7231844335302459260950) (lf 14832803997) (lf 14832803997)) (lf 3227943)) (node (node (lf 53328528777241) (lf 1035927981396901942) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421881) (lf 1103509463061299236) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099005867797004452) (lf 855785095410728998) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3539321) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 14631141466) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 134705074077790) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1044939579503476798) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 12885426187) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637881009) (lf 1026943872557383734) (lf 15637881009) (lf 15637881009)) (node (lf 990906280989769868) (lf 1071957875511640072) (lf 990906280989769868) (lf 990906280989769868)) (lf 7986667575)) (node (node (lf 46732801187861) (lf 105557948629016) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 1008926176989413466) (lf 3557187603) (lf 3557187603)) (node (lf 1540295950055694358) (lf 6051252713483388846100) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3227913)) (node (node (lf 121506840682651) (lf 7822239228152575868956) (lf 121506840682651) (lf 121506840682651)) (node (lf 12013887643) (lf 1103489669972656136) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862815) (lf 8191291199919214952470) (lf 140202833862815) (lf 140202833862815)) (lf 3162431))) (node (node (node (lf 2483101701) (lf 116553869885451) (lf 2483101701) (lf 2483101701)) (node (lf 160531180961796) (lf 105565196386356) (lf 160531180961796) (lf 160531180961796)) (node (lf 117111747289283) (lf 5682227753418909384712) (lf 117111747289283) (lf 117111747289283)) (node (lf 13503584176538181550126) (lf 8191291225207982391364) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695889) (lf 1144031961552699403) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 117660629778496) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (lf 16712130793)) (node (node (lf 30238650343447) (lf 15302492184) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 123159530176596) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034138836) (lf 8560054943508725055508) (lf 15034138836) (lf 15034138836)) (lf 3211543)) (node (node (lf 8117414157133615939724) (lf 8486457122796149047324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564735) (lf 134702523645972) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 882806692369694746) (lf 193520556703776) (lf 193520556703776)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 1026940573888233524) (lf 125906229436549) (lf 125906229436549)) (node (lf 14362984642) (lf 6124994647185017716744) (lf 14362984642) (lf 14362984642)) (lf 860209)) (node (node (lf 3288604689) (lf 819740897712504856) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 116561923440712) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 6493947545257412608012) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1720444884563640382)) (node (node (lf 13745439023113) (lf 125358956036120) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 1026943874973302874) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867162) (lf 8560172037099036901396) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440925)) (node (node (lf 12819112095) (lf 1144039660147687452) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 1103473178908606496) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 7674755349754201849888) (lf 1859683) (lf 1859683)) (lf 3490135))) (node (node (node (lf 221195) (lf 954862082686615563) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 981896881167351862) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 828750301493461000) (lf 120410282221763) (lf 120410282221763)) (lf 1859763)) (node (node (lf 1812111379) (lf 15302230040) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 136354743648328) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1044936278015803404) (lf 1744981) (lf 1744981)) (lf 17249018049)) (node (node (lf 14698111123) (lf 864785696924631068) (lf 14698111123) (lf 14698111123)) (node (lf 12953526455) (lf 1117019166726881382) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701915) (lf 828753600967917590) (lf 69825498701915) (lf 69825498701915)) (lf 3195179)) (node (node (lf 87045020344130017658339344) (lf 12886310976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691389089) (lf 1103489671985922086) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 999900283486847014) (lf 1892455) (lf 1892455)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 136354744074360) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 1103496271069052996) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 1044942878038360132) (lf 7047274569) (lf 7047274569))) (node (node (lf 7526974222789667537028) (lf 116561923440651) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044936280432230564) (lf 1144039661892517942) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436465227) (lf 8781532959386884407304) (lf 5436465227) (lf 5436465227)) (lf 16712130743)) (node (node (lf 99516339626117) (lf 1035933474257109016) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 125359359623264) (lf 12148170899) (lf 12148170899)) (node (lf 16577716439) (lf 7231844334202947633172) (lf 16577716439) (lf 16577716439)) (lf 3195149)) (node (node (lf 103914386186381) (lf 7822284264148849655836) (lf 103914386186381) (lf 103914386186381)) (node (lf 103366039781530) (lf 1103509461182251016) (lf 103366039781530) (lf 103366039781530)) (node (lf 140202699579599) (lf 828750302701420570) (lf 140202699579599) (lf 140202699579599)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 123151744958475) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 981896881033134132) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 7674476113383164837896) (lf 117111747289221) (lf 117111747289221)) (node (lf 139654017630382) (lf 8560289163674697580624) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1433759) (lf 125359359090784) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 119859653066816) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7010429357724455305228) (lf 1712209) (lf 1712209)) (lf 16712016057)) (node (node (lf 84022336846697872777953286) (lf 981901273039798296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 126458065109076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 7674638249566820237332) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 2214846491) (lf 8043744272225569259548) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956063) (lf 1103509461987557396) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821471) (lf 8560226083593100328986) (lf 17248821471) (lf 17248821471)) (lf 3178833))) (node (node (node (lf 319495) (lf 100067101294603) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 123157382692916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126458200178882) (lf 7674521149379438624776) (lf 126458200178882) (lf 126458200178882)) (lf 974931)) (node (node (lf 10805715085) (lf 1008892084880637976) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 136353133035592) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 7674539165976971395084) (lf 5839167571) (lf 5839167571)) (lf 140204310388959)) (node (node (lf 1261025489527685128) (lf 125359358738456) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015642841239) (lf 1144039664308437082) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 8560226080294565445652) (lf 15101305051) (lf 15101305051)) (lf 3211553)) (node (node (lf 14966579355) (lf 954862088592457780) (lf 14966579355) (lf 14966579355)) (node (lf 140200551833775) (lf 1103503965234642976) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007363) (lf 8781397866791225835556) (lf 15504007363) (lf 15504007363)) (lf 3539291))) (node (node (node (lf 1269899) (lf 12080021511) (lf 1269899) (lf 1269899)) (node (lf 11879637129) (lf 7896161326730020814902) (lf 11879637129) (lf 11879637129)) (node (lf 981897982089117834) (lf 8781388844198808289288) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007269)) (node (node (lf 12013707411) (lf 819754091852234776) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381430800) (lf 17046683720) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681532436) (lf 8191264172823892541452) (lf 186922681532436) (lf 186922681532436)) (lf 3219847)) (node (node (lf 18143888236557) (lf 1008900885000749084) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 1144050660095803512) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909938767) (lf 7453277321781414592534) (lf 52232909938767) (lf 52232909938767)) (lf 3211569)) (node (node (lf 106113677910173) (lf 1671340) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 1103512761730449446) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608643239) (lf 8781559997477323096102) (lf 128108608643239) (lf 128108608643239)) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 1144030865128407124) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197630113) (lf 1103496269726875696) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638257831) (lf 882806693846089776) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887580933094851559428) (lf 981884780365135883) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416589989) (lf 9371900852629469298742) (lf 12416589989) (lf 12416589989)) (node (lf 121509793849485) (lf 8781442887394336833544) (lf 121509793849485) (lf 121509793849485)) (lf 8121147495)) (node (node (lf 12013756563) (lf 1035926877187244056) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 1144030867275890772) (lf 11879686289) (lf 11879686289)) (node (lf 14832803989) (lf 7674521155976508391444) (lf 14832803989) (lf 14832803989)) (lf 3318163)) (node (node (lf 1279039888305635348) (lf 810733699665920028) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819341483) (lf 1103463281693196296) (lf 12819341483) (lf 12819341483)) (node (lf 105785658228184424395685918) (lf 936849887629803542) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391797))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 1144050656337707128) (lf 11476983971) (lf 11476983971)) (node (lf 1859779) (lf 1103512764146368586) (lf 1859779) (lf 1859779)) (node (lf 16712016103) (lf 1044949475108126800) (lf 16712016103) (lf 16712016103))) (node (node (lf 385031) (lf 963886874261880843) (lf 385031) (lf 385031)) (node (lf 1342097980609806346) (lf 12885491776) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449862223) (lf 8560226073697495678984) (lf 7449862223) (lf 7449862223)) (lf 16577781943)) (node (node (lf 954848892909928580) (lf 123151745351704) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466515) (lf 15436709990) (lf 1466515) (lf 1466515)) (node (lf 14430134423) (lf 828752501322055700) (lf 14430134423) (lf 14430134423)) (lf 3162383)) (node (node (lf 103914654638221) (lf 1008892084880998428) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548445) (lf 134702523580428) (lf 1548445) (lf 1548445)) (node (lf 9371954918371161129118) (lf 7674593216869081333786) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 819740897712504843) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 1026937275353301044) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878448541828) (lf 5903624711100845686792) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 909417)) (node (node (lf 1140957193) (lf 1867915) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580123788) (lf 1035953271506518080) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436416017) (lf 8559955859918876213260) (lf 5436416017) (lf 5436416017)) (lf 2007261)) (node (node (lf 118209782210711) (lf 1117009263874179096) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578646) (lf 119861129461846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 936849887495585812) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195163)) (node (node (lf 4228112411) (lf 119857237147676) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 134702523662358) (lf 12953575599) (lf 12953575599)) (node (lf 15101304993) (lf 855785095008075808) (lf 15101304993) (lf 15101304993)) (lf 3391829))) (node (node (node (lf 79791760533807327459983364) (lf 123156845821963) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 126455917625396) (lf 15503515811) (lf 15503515811)) (node (lf 1477237857751474184) (lf 6272586614173472079880) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 2023669)) (node (node (lf 14026940553) (lf 1144000075715018776) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 1144031961552699464) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 7674566187574735667212) (lf 14295916739) (lf 14295916739)) (lf 1153061708849987774)) (node (node (lf 10404368998033136959498) (lf 1867800) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651925158) (lf 15302656096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 8559982887014198624278) (lf 15101305037) (lf 15101305037)) (lf 3309861)) (node (node (lf 1318945) (lf 954863188104085558) (lf 1318945) (lf 1318945)) (node (lf 175926223028272) (lf 1103489671851704356) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 828755801064947750) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 1008911880453079196) (lf 1008926174841929818) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595480224) (lf 134702926594110) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16577847527) (lf 8781695110963702595632) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479126669) (lf 963875879145439243) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637880997) (lf 8265123229802647207990) (lf 15637880997) (lf 15637880997)) (node (lf 121509793800333) (lf 936849886690279432) (lf 121509793800333) (lf 121509793800333)) (lf 8523800663)) (node (node (lf 29139004497941) (lf 954863182198259736) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 14362968150) (lf 1466419) (lf 1466419)) (node (lf 1540295950055694418) (lf 7231817312605183361044) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3547567)) (node (node (lf 88521223397525) (lf 98966515908636) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819259563) (lf 1103473177297993736) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862875) (lf 7674728322658879438870) (lf 140202833862875) (lf 140202833862875)) (lf 3359031))) (node (node (node (lf 1089541) (lf 98965375057944) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 100067638165556) (lf 15235113123) (lf 15235113123)) (node (lf 46734143692867) (lf 1103512766159634536) (lf 46734143692867) (lf 46734143692867)) (node (lf 8523735143) (lf 1071984267011932264) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187979) (lf 1144030862041055243) (lf 1187979) (lf 1187979)) (node (lf 11745452195) (lf 13691781184) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 5682263784414951669772) (lf 16040730831) (lf 16040730831)) (lf 206716307161192)) (node (node (lf 954862087519248516) (lf 117661435084824) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 169328347856916) (lf 1026938377012428884) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711950551) (lf 7674593213570546450452) (lf 16711950551) (lf 16711950551)) (lf 3293455)) (node (node (lf 6936696433977169445004) (lf 13691486236) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058221) (lf 1103472078591655956) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 7674638252865355120666) (lf 53332689952801) (lf 53332689952801)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 963856087935844363) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 9371900851529957670964) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843523) (lf 7674512142180183867400) (lf 15503843523) (lf 15503843523)) (lf 7449944113)) (node (node (lf 2214731785) (lf 16644137080) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 126456722931776) (lf 3288719403) (lf 3288719403)) (node (lf 123159329751244) (lf 8559964867118130970636) (lf 123159329751244) (lf 123159329751244)) (lf 2089087)) (node (node (lf 117659959279767) (lf 125358687567896) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015777091751) (lf 1144039664040001622) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 7674701299961603538964) (lf 122610245066907) (lf 122610245066907)) (lf 3326235)) (node (node (lf 6375858207) (lf 1035953269090598940) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117039) (lf 1103509462121775126) (lf 140200686117039) (lf 140200686117039)) (node (lf 17248821409) (lf 1044936279357980704) (lf 17248821409) (lf 17248821409)) (lf 3359063))) (node (node (node (lf 9664798852) (lf 864790088797028363) (lf 9664798852) (lf 9664798852)) (node (lf 127005875298467) (lf 105565330604086) (lf 127005875298467) (lf 127005875298467)) (node (lf 1486237360290619402) (lf 7674539163777948139528) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 116559775957016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 1144037459110920264) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 7674638245168773726220) (lf 14430134419) (lf 14430134419)) (lf 17249067233)) (node (node (lf 120407060603027) (lf 16643981336) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 7674566193072293806102) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 53330676293661) (lf 12215222326) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 1103512761596231716) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003056068993060733092) (lf 882806693175001126) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1117012565899018330) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 134705745166440) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 909834889216999492) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 1144019866924613643) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637815433) (lf 123157516910646) (lf 15637815433) (lf 15637815433)) (node (lf 990904631520952460) (lf 8560145008904202862600) (lf 990904631520952460) (lf 990904631520952460)) (lf 17114800375)) (node (node (lf 99516339626131) (lf 954868679756480536) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 125358956970074) (lf 12282405043) (lf 12282405043)) (node (lf 14967038163) (lf 6125039689778361270292) (lf 14967038163) (lf 14967038163)) (lf 3260681)) (node (node (lf 86322065875085) (lf 8043600157037493141532) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466222563498) (lf 1103492968507588616) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610245099727) (lf 8560226081394077073430) (lf 122610245099727) (lf 122610245099727)) (lf 3244351))) (node (node (node (lf 4630585349) (lf 116557561364504) (lf 4630585349) (lf 4630585349)) (node (lf 1315079680977813508) (lf 954862082686779444) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 125907840311491) (lf 5903588682303826657288) (lf 125907840311491) (lf 125907840311491)) (node (lf 140203773452495) (lf 8560289157077627813956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302667) (lf 1008926169741606923) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 9371909865326282195008) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 6272559594774731063308) (lf 1827023) (lf 1827023)) (lf 16712130745)) (node (node (lf 47830836387863) (lf 126457528238104) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 15302557780) (lf 101716973625493) (lf 101716973625493)) (node (lf 16644751572) (lf 828759098391920660) (lf 16644751572) (lf 16644751572)) (lf 3227927)) (node (node (lf 8117414155484147122316) (lf 116558702215196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356211759) (lf 1103489670777962516) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321437) (lf 936849887898239002) (lf 15101321437) (lf 15101321437)) (lf 3244363))) (node (node (node (lf 13221798021) (lf 1116978478823964700) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15436726466) (lf 6272568599774962565128) (lf 15436726466) (lf 15436726466)) (lf 663601)) (node (node (lf 5436088337) (lf 864776894657298456) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 15302492232) (lf 3154468903) (lf 3154468903)) (node (lf 123159329751184) (lf 828747003226963980) (lf 123159329751184) (lf 123159329751184)) (lf 1720444884563509310)) (node (node (lf 18143619768329) (lf 1035947767908483096) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802102669479) (lf 123159932829786) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253801626) (lf 7674755343157132083220) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490077)) (node (node (lf 14966595743) (lf 126454307012636) (lf 14966595743) (lf 14966595743)) (node (lf 17114325175) (lf 1103478676466827296) (lf 17114325175) (lf 17114325175)) (node (lf 15504023779) (lf 8191291205416773091360) (lf 15504023779) (lf 15504023779)) (lf 3359067))) (node (node (node (lf 352267) (lf 954862086377865268) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 125358017265718) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 7231844327605877866504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1728691)) (node (node (lf 1812127763) (lf 1409048) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 15435874376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 186922681647172) (lf 1071957875780075532) (lf 186922681647172) (lf 186922681647172)) (lf 17248821441)) (node (node (lf 8043492070650799079562) (lf 112161730035740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 1144040764491153510) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701911) (lf 7674593214670058078230) (lf 69825498701911) (lf 69825498701911)) (lf 3260715)) (node (node (lf 87046200935750735069642768) (lf 15302230088) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197744825) (lf 1103496269055787046) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616103) (lf 1044936279760633894) (lf 61029942616103) (lf 61029942616103)) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 15436447846) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1103503967650562116) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 1071964475802632260) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046280383705464964) (lf 119860458373131) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044931881714614408) (lf 126456051843126) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6376005711) (lf 7674755336560062316552) (lf 6376005711) (lf 6376005711)) (lf 17114783975)) (node (node (lf 117108525670533) (lf 12885426200) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499315) (lf 15034056800) (lf 1499315) (lf 1499315)) (node (lf 14967038103) (lf 7453205263087864905748) (lf 14967038103) (lf 14967038103)) (lf 3244301)) (node (node (lf 121506572230797) (lf 1026926278626246684) (lf 121506572230797) (lf 121506572230797)) (node (lf 104465551409306) (lf 1103512759717183496) (lf 104465551409306) (lf 104465551409306)) (node (lf 140202699579551) (lf 7231844337501482516506) (lf 140202699579551) (lf 140202699579551)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 139646432641035) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 125358017249332) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 8190984947447971807240) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 8781695128555888640080) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 15033171979) (lf 1695903) (lf 1695903)) (node (lf 103915728511117) (lf 9371927879724791709760) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465225) (lf 7231790286609372577804) (lf 5436465225) (lf 5436465225)) (lf 9445854497302812360888)) (node (node (lf 84023517438318590189256710) (lf 1008922871206674456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 136353669906516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232909840411) (lf 8191147083631627206676) (lf 52232909840411) (lf 52232909840411)) (lf 3408153)) (node (node (lf 2214846487) (lf 1026938373254332444) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 1103469879702585366) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321377) (lf 8560289133987883630618) (lf 15101321377) (lf 15101321377)) (lf 3211601))) (node (node (node (lf 1122313) (lf 105564659515403) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 1035953270701211700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 8559964864919107715080) (lf 57729796874309) (lf 57729796874309)) (lf 974899)) (node (node (lf 11879456909) (lf 125354794778648) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 14227767368) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8559982881516640485388) (lf 6107603027) (lf 6107603027)) (lf 140204310257855)) (node (node (lf 1261025489527668744) (lf 1035951066443415576) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 100617327796375) (lf 126458467762266) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 8781587009179482718228) (lf 14832853205) (lf 14832853205)) (lf 3244321)) (node (node (lf 12819095703) (lf 981883686356729908) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833759) (lf 1103509462792863776) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 8781442902787499622436) (lf 15504007331) (lf 15504007331)) (lf 3162463))) (node (node (node (lf 1400971) (lf 12080021515) (lf 1400971) (lf 1400971)) (node (lf 15637815463) (lf 8043735279319965663286) (lf 15637815463) (lf 15637815463)) (node (lf 114912724082885) (lf 828753600028393480) (lf 114912724082885) (lf 114912724082885)) (lf 2007253)) (node (node (lf 14161191059) (lf 98960878764056) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 1144050653250650184) (lf 11879702701) (lf 11879702701)) (node (lf 14832804051) (lf 8781559983183671934988) (lf 14832804051) (lf 14832804051)) (lf 3227907)) (node (node (lf 15944730714125) (lf 125355869569052) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 136354877866086) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 7674638250666331865110) (lf 69825364451415) (lf 69825364451415)) (lf 3244337)) (node (node (lf 123705863954589) (lf 963886880033259604) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171361) (lf 134702523826218) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040927463) (lf 8560289140584953397286) (lf 16040927463) (lf 16040927463)) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 125358688272470) (lf 123708011454609) (lf 123708011454609)) (node (lf 7121298999747529801888) (lf 1103503966308384816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911075) (lf 936849889374634032) (lf 16040911075) (lf 16040911075))) (node (node (lf 1206973497100812292) (lf 1008906378532012043) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879620745) (lf 8043744286519220420662) (lf 11879620745) (lf 11879620745)) (node (lf 121510062301381) (lf 855785093397463048) (lf 121510062301381) (lf 121510062301381)) (lf 8121147479)) (node (node (lf 14161240211) (lf 12080021528) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 981902380201885782) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295802005) (lf 8559964871516177481748) (lf 14295802005) (lf 14295802005)) (lf 3449251)) (node (node (lf 1279039888305635340) (lf 8043591149838238384156) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819341467) (lf 1103464381204840456) (lf 12819341467) (lf 12819341467)) (node (lf 105785658223678075989245982) (lf 999900282413105174) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424565))) (node (node (node (lf 1597587) (lf 85763786211339) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 7822239241346715402292) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1103509466014089296) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 1071971072872398928) (lf 16712016101) (lf 16712016101))) (node (node (lf 647199) (lf 963886877818667092) (lf 647199) (lf 647199)) (node (lf 1342097980609806346) (lf 1116998268757803072) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14027448523) (lf 8560289124092278980616) (lf 14027448523) (lf 14027448523)) (lf 16577650871)) (node (node (lf 954862087519248530) (lf 15301410840) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 16644669560) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 7674584206371291693076) (lf 14967038103) (lf 14967038103)) (lf 3211535)) (node (node (lf 121506840682637) (lf 10469572636) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559221) (lf 1103496267310956556) (lf 12953559221) (lf 12953559221)) (node (lf 9371954918370892693662) (lf 8560036932408750424090) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 112160655245323) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 8486457135990288580660) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276495052932) (lf 6493920521460625080328) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 909393)) (node (node (lf 2214731789) (lf 15435874315) (lf 2214731789) (lf 2214731789)) (node (lf 846771849111306380) (lf 15302393920) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502259728) (lf 8781316788803793485836) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007229)) (node (node (lf 100066162565266) (lf 1144030862041055256) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015777091763) (lf 1026943874704867414) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287405265141786) (lf 999900282278887444) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244315)) (node (node (lf 6375596059) (lf 1026943870812553244) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 1103489670912180246) (lf 12953575583) (lf 12953575583)) (node (lf 123709890896033) (lf 882806692772347936) (lf 123709890896033) (lf 123709890896033)) (lf 3424597))) (node (node (node (lf 9740205138888510980100) (lf 123156846174304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 136351522422836) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 6493947543058389352456) (lf 1663051) (lf 1663051)) (lf 2007267)) (node (node (lf 11879587985) (lf 98967589650456) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1008926169741606984) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 828753600296828940) (lf 14295916691) (lf 14295916691)) (lf 1153061708313116862)) (node (node (lf 10671595675) (lf 136354743648280) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925142) (lf 1117018066946818144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 6493974572352735019030) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 53328528793625) (lf 981884785868357686) (lf 53328528793625) (lf 53328528793625)) (node (lf 175926223028256) (lf 1103496268921569316) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474179749) (lf 828759099599880230) (lf 128108474179749) (lf 128108474179749)) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 1008911880453079184) (lf 125358956707930) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933327044768) (lf 134703329247300) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805726941351) (lf 882809992917844030) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 981890277923356683) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637717129) (lf 1026940574022451254) (lf 15637717129) (lf 15637717129)) (node (lf 990906280989769924) (lf 999900281473581064) (lf 990906280989769924) (lf 990906280989769924)) (lf 8523800631)) (node (node (lf 46731190542357) (lf 125356539822104) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 1117010369023246422) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 7674539170375017906196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178761)) (node (node (lf 88521223397517) (lf 9150395794262824747036) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819259547) (lf 1103478674856214536) (lf 12819259547) (lf 12819259547)) (node (lf 140202833862871) (lf 8560172038198548529174) (lf 140202833862871) (lf 140202833862871)) (lf 3424567))) (node (node (node (lf 872488965) (lf 105557411430411) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 8043645206227906461748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459205866317692932) (lf 5460866824533992112136) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8523735119) (lf 7674755369545411149892) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302673) (lf 981902372551442443) (lf 1302673) (lf 1302673)) (node (lf 783720904639398026) (lf 116561118134336) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695947) (lf 5903624713299868942348) (lf 1695947) (lf 1695947)) (lf 25233924214)) (node (node (lf 1237015) (lf 119860458373144) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 9371909876321398472788) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950549) (lf 8560036929110215540756) (lf 16711950549) (lf 16711950549)) (lf 3326223)) (node (node (lf 8117288054694580748428) (lf 8043735265026314502172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685058205) (lf 1103473178103300116) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 8191147086930162090010) (lf 193520556818512) (lf 193520556818512)) (lf 3539273))) (node (node (node (lf 13221601413) (lf 981870486713761803) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 8043744285419708792884) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909059) (lf 8559955857719852957704) (lf 15503909059) (lf 15503909059)) (lf 7449747505)) (node (node (lf 3288473609) (lf 17046683659) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 6125012663782550487052) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 69826438225983)) (node (node (lf 963870386419851410) (lf 1144031961552699416) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091735) (lf 126458199326806) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 8560145015501272629268) (lf 122610245001371) (lf 122610245001371)) (lf 3375389)) (node (node (lf 10805829787) (lf 15302098972) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 134702523695130) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345375905) (lf 1071957877122252832) (lf 141302345375905) (lf 141302345375905)) (lf 3408215))) (node (node (node (lf 1138699) (lf 98960878764043) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652258) (lf 12214403126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455107) (lf 8559982879317617229832) (lf 113813212455107) (lf 113813212455107)) (lf 2023603)) (node (node (lf 1204243) (lf 119858310889496) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 126459138850888) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 909828289194442764) (lf 14698569875) (lf 14698569875)) (lf 17249067201)) (node (node (lf 14698127515) (lf 17046683672) (lf 14698127515) (lf 14698127515)) (node (lf 106115288719541) (lf 139653010145376) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 8560009908611962896406) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 53328528744465) (lf 1008911881190768704) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691421857) (lf 1103478676869480486) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099004218327990436) (lf 909828290939273254) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 15033794656) (lf 2885984291) (lf 2885984291)) (node (lf 11880144581317376901187) (lf 134706147819630) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1908841) (lf 936856486981271620) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 117653516124167) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637880969) (lf 1035953270835429430) (lf 15637880969) (lf 15637880969)) (node (lf 990906280989720716) (lf 7453367386077380771848) (lf 990906280989720716) (lf 990906280989720716)) (lf 16712130791)) (node (node (lf 117108525670547) (lf 981890277923356696) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482931) (lf 14631403610) (lf 1482931) (lf 1482931)) (node (lf 1761491) (lf 6493974571253223391252) (lf 1761491) (lf 1761491)) (lf 3293449)) (node (node (lf 103914386186389) (lf 8264961085922410414108) (lf 103914386186389) (lf 103914386186389)) (node (lf 104466222563482) (lf 1103496267042521096) (lf 104466222563482) (lf 104466222563482)) (node (lf 140202699612375) (lf 8560289131788860375062) (lf 140202699612375) (lf 140202699612375)) (lf 3277119))) (node (node (node (lf 1409392645) (lf 117653515730955) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 1035926877187407924) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 6272523563778688778248) (lf 125908377182403) (lf 125908377182403)) (node (lf 140203773452463) (lf 8781695121958818873412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433739) (lf 14630469643) (lf 1433739) (lf 1433739)) (node (lf 103915460059277) (lf 8265123235300205346880) (lf 103915460059277) (lf 103915460059277)) (node (lf 1958095) (lf 6493920523659648335884) (lf 1958095) (lf 1958095)) (lf 17249018089)) (node (node (lf 47832447000599) (lf 1671192) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 1117018066141511764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644833494) (lf 7231916391796985692180) (lf 16644833494) (lf 16644833494)) (lf 3277079)) (node (node (lf 8117414157133615890572) (lf 9150539909450900865052) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823350956087) (lf 1103496267847827476) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212065) (lf 7674728324857902694426) (lf 123710025212065) (lf 123710025212065)) (lf 3260747))) (node (node (node (lf 73735) (lf 1144000075715018763) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 9150566944242804670516) (lf 1368103) (lf 1368103)) (node (lf 15436792002) (lf 6493929528659879837704) (lf 15436792002) (lf 15436792002)) (lf 7047094321)) (node (node (lf 5436219409) (lf 85766739034136) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 126457528238152) (lf 4228243499) (lf 4228243499)) (node (lf 123159329734800) (lf 7231817308207136849932) (lf 123159329734800) (lf 123159329734800)) (lf 141304358953183)) (node (node (lf 18143619751945) (lf 14630469656) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669463) (lf 15302606938) (lf 135802102669463) (lf 135802102669463)) (node (lf 990912328639266970) (lf 8560199058696801173524) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522845)) (node (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (node (lf 17114325167) (lf 134702523744288) (lf 17114325167) (lf 17114325167)) (node (lf 15369789635) (lf 8560226086891635212320) (lf 15369789635) (lf 15369789635)) (lf 3391835))) (node (node (node (lf 614411) (lf 963869282075574283) (lf 614411) (lf 614411)) (node (lf 15637733541) (lf 13691699254) (lf 15637733541) (lf 15637733541)) (node (lf 927853687049044106) (lf 7674566185375712411656) (lf 927853687049044106) (lf 927853687049044106)) (lf 1108019663920054450)) (node (node (lf 10134659219) (lf 136350985551896) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1144040757645852744) (lf 1450033) (lf 1450033)) (node (lf 186922681647124) (lf 7453340366678639755276) (lf 186922681647124) (lf 186922681647124)) (lf 1157564758855778496)) (node (node (lf 1286173) (lf 954857689472204828) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 16644866168) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701903) (lf 8560036930209727168534) (lf 69825498701903) (lf 69825498701903)) (lf 3309867)) (node (node (lf 87046201075363972919820304) (lf 1409096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691323553) (lf 1103503965637296166) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012188368994) (lf 1071957877524906022) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3457383)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 1144040760733057126) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1103509465208782916) (lf 15235326147) (lf 15235326147)) (node (lf 8121032777) (lf 936859785516154954) (lf 8121032777) (lf 8121032777))) (node (node (lf 385041) (lf 123158993305611) (lf 385041) (lf 385041)) (node (lf 1044936279761125512) (lf 136351656640566) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449747535) (lf 8560199052099731406856) (lf 7449747535) (lf 7449747535)) (lf 17114783959)) (node (node (lf 117110136348821) (lf 13690798104) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 1117015866581385312) (lf 12282388643) (lf 12282388643)) (node (lf 2023639) (lf 7674566191972782178324) (lf 2023639) (lf 2023639)) (lf 3260685)) (node (node (lf 88521223348365) (lf 8486367050803601473564) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581245) (lf 1103463281961631756) (lf 1581245) (lf 1581245)) (node (lf 9371954918371161194702) (lf 7674566195271317061658) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 94568469200907) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436579) (lf 13691682868) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 8781280757807751200776) (lf 125908377182341) (lf 125908377182341)) (lf 139654017433774)) (node (node (lf 1695919) (lf 1117015860944044043) (lf 1695919) (lf 1695919)) (node (lf 103915460010125) (lf 1026943873228472384) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 7453151215494289850380) (lf 6510223439) (lf 6510223439)) (lf 2105589)) (node (node (lf 84023517546408279848181766) (lf 125358553333784) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 8560081965106489327636) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490073)) (node (node (lf 4228128799) (lf 117658213859356) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719620923834398) (lf 1103472078725873686) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025113761) (lf 828753601639006240) (lf 123710025113761) (lf 123710025113761)) (lf 3244369))) (node (node (node (lf 40133852209157) (lf 116559775957003) (lf 40133852209157) (lf 40133852209157)) (node (lf 10847144912193109417990) (lf 15302295604) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 5903651732698609958920) (lf 44535120437257) (lf 44535120437257)) (lf 811091)) (node (node (lf 14026940557) (lf 1035913683047514136) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 981902372551442504) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 828750301761896460) (lf 6107619411) (lf 6107619411)) (lf 140203773386943)) (node (node (lf 1269787) (lf 15033171992) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 8560289130689348747284) (lf 14832853197) (lf 14832853197)) (lf 3277089)) (node (node (lf 14966579351) (lf 125356406571060) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588483047582) (lf 1103473179177041956) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1035953273856082082) (lf 936849888569327652) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211615))) (node (node (node (lf 1663115) (lf 12080734260) (lf 1663115) (lf 1663115)) (node (lf 12416508041) (lf 1026937275487518774) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082829) (lf 8781397851398063046664) (lf 114912724082829) (lf 114912724082829)) (lf 2007221)) (node (node (lf 10403111059) (lf 112162266054680) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 963886882180743252) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 8560289126291302236172) (lf 14295916741) (lf 14295916741)) (lf 3260675)) (node (node (lf 18143888187405) (lf 11544002588) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 139653412798566) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418639) (lf 8191147084731138834454) (lf 69825364418639) (lf 69825364418639)) (lf 3260721)) (node (node (lf 123708011454623) (lf 981901278542774356) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 1103503965905731626) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 8781695105466144456742) (lf 131407277777063) (lf 131407277777063)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p30922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb023bdc2d101a60f8c17d47738ef61dca7a7c1c500b60d047a74fab83aa16f41054fa98b9608323cac7350f291ee62d285a709d2155a3ccc7e50f31103e36086c90811101e20786c3080d1dbe3cd87b88e8720543a14703802a1c0c3b74fa783a203027d2c0491cb93e8e17686429f43010c06c806c84bb016c12e4f6f817a3dba395c5cb041502ae39580aa9f3f016c1a08efe9f3b03ac25480c09f3703ac7ccc4ab01813e5e78b80869f2b181422c472781561ecc3934eff9dfe02aa77bc2d51ded3e4e0758f908f67205c3d94f9180fa0b84060447980fe11e27c7c52102911c9602b80ab0e4a20543878067000e3be27c6c0e704153c2e0558f0b027911ee03f847a9f170b8c0604f8988be131a7c3c50b1e493e161a08f029f0700bc0434f19805e3c627c0c2f30c7d3dfe176863e9efb02f40578f6a8e5f1cbc0554f7b8d9e0f027bcc0ab0e4a205438780669eef141c29c4f7580ae055409e4f738e261efa7b8c72501553be677c825c9edf02ec31f4f6d843e0b227b5c5cb09a93d9e02b8f668efb1c4c3be4f69819a01ae02b806a9ecf00cc0314f6582aa03341678f029ec7015c3db4f1180ae00d423080649e07015c78887e50ede096c00880071e053c4602b87170e723c4277fceff04bd1e5e3fc87969e0f02ac78381f89ec31cd43a347778fca1dda7afc0bf09a93d760ef851d02911eb640287ac9eb7087c1624f5981ee3ca278bcf1701553d5e39380aa9eab3d141f44f539e4e07ca7a8c7130e393d3e07a813a9e9b137c2b88540854b01d41524f4b8f821e6c3914f498eee1f943904f478d0615cc3c84f1580f2037415d8f149e8b202c3d04f439e82241c524810f13193d067a0810d022226d27a0c94302262382381c7e50e053cfe26e8ef48e171c2c3e444d789ae16c279ec6830d593cee40f87d790321f5a405c80d10151cb639680aa8fa71f4c3f888228f8b20643e24f3984e20d9279bceed06553cd634685750da93cce4098e449e631e2c3d388130d5d1ffe06d87fe9e5f0bcc796c4ad0c7d206e40e881b1ddd3cae25680c09e5307741a781468ee320543b8476b900a1daa793c75d0e2720143894f2580b202ac78581409e473bb43564f21808a39ca38dc8170e353c560268098854f01d402d82191e2a0a9c3b48f1f902e1dca77fceff0ed53c7610284109e37016c78a4f198156021478bc725102a1c62394c72901553c5610c825c9e2703a42e5820e9e23018c002813a8107020c17d871b0ef7205c3bd4f0f80fe3c3625380c08f031e040554735900a1cd2785c7351dff201439447818e563a2c09d47058e0a1e023ffc079033e1ffa398c8150e613abe02c8033019a05543dbc06301563abc38747498ff21d223b3ceff0ecd1d160e1813a8e0320543b346fb902e1d12005c1630e8a1d2437d87010e4e1edc055800b08d13c263ac81f49e0f3abc3ac4f0581ee051a39bc7370ff21db2781c13b00c63c063988eff902a1c3a77ec04300d939fe03f8e7e9df71c143b74ef98ede02ac382872c9def086412d4eaf902a1c923ffc04b01311c2638487fe9c97392c3554e9984923a62727c6831c9d1e46260861f1d5d1c363868790844f089c11486769deb13dc3e486af0e171c2c4084ef383d616c2778c08d092d3bbe34186d49ddb20243c2c8190f093b9e33f8ee68e0f202c38387a107c93bae17b83e49dd3136c27b46918d221432773c31506713b96085832c9dc7198c1964ee18d061aba76fc22300553b760f685b09db71f1c27b4ed98fde1c2c3d183e69daf1a3c36a4ed583e20f9a3c6c81d0f193b4e2d787c510321faa3c3c78707ce1c1c3d04ed1903620743c14ecf861e0cb2766c13706893b2e3a987c7901a1f1a3eac7d5103a1d3a764c6950dc51cfe385873e9d8f1f0c762c81d0fa93b0e383878f06893b063e187cd903a1f3275fc39707320c8c1574ebd8ea63aee40687869d7308b417682ae9d6f1a4c75ac1370a1d3ace1d586ca85d30ba41574eb18ad210e42474eaf8d563ab62d784d7901620343f644cd899a02cc26b45e98cf617a2755c6eb0d790d0e34783b706853aa626d84f49d4f006401384428443088410f839a9d4b0e5c1cd8ea380fa087c17582ae9d430f241cb45238a4e148c0844e9f8d821b242b2820d0416074c2044e9d866603ec09145cf8842173a74dc07f095e108423d4e998cfe0de41d383369d2f0e8c1cd4e95896a077c29385a08f2720543c94e938dde3a461d486ca9d1f02cc05e820a9d1b115435184529d171fe439b4e8988aa3a1e2fc86010ced3a161d08317066d3a0e05c802a8447088411186769d0312bc2294e7f896211ea73ec6bb0a7139ee074806c9cf303840e882089cef12e40604e758aca124a739c0e100d91f7640a87dc9ce303dc09242118aca125a106c211015e0832737c5bf1cdb12ac26a4e6b81ce0c2a734c2e70c81173e03f84af08e9171e2e785c70d95399e25584d5015e1692732c67f049217c22dbc1d50412082c37a85b70d95398e25485a3883211522cfc5a3017a167a730c4a909a9397e25484549cbb03940364e5b8952114a72cc253047e00aa72bc56d07621b2a72ac56d0d95394e2b286ca9ca318447204e4f8d5a39363698e4b900e392640e881a9c8f041c0ba4e458d121aba721c4e509ce00aa720c22505d209ba71fc57109be14fa58fc4c1163d) (ReplayFast.packedGroup 6 0x5847b0813ca1db015401550eb842e0a92874c6ed0dc1439e2ed90e58d4a19da871c0b301621b7c31f4773859a0bec3b982a4a1c314840eb80ff029d437e28c90dd896a116285bc4af216d436e18a83af067143662948442a1af3aec3d050d58816068c36550d387860c741ca50d18ada025c0db50cf9c921b42866c1e50b61432e2d890c98fca208a863c303082143161208336a1871bcc36550c18ac61b2a096c4e90aa5049e0968019024d42fe3a887eaa17b19c42f450bb85d60f7a85cc6270bd142de21084548893025c16444418882007422450b581be0272859c04f090642c620d8442a15f19cc2f750ad862e0e6a2a3c57d0a8d42ae2718508a153093c19d50a782de06d2852c4390a11428e3538366a14315d42d8509f874e092419e4345861e0edc1a2509d8ce217ac2f48055083a110a84dc3a70d95426621c85eea12f0814205509587660e5a849c561211d42463f585aea11f05bc2a9508d8bb200aa845c5730a854226039807720c2421e26e8edb0fb142160f885b2a0ff41fc1965083823a1422840c5d90bae00aa83fc65d0d5d41f625d85aea0f713dc27a810b085606dc24b81e5097616ca83cc4e30aa141de3368550a0eb19ec365507387461b2a7a2cf4507cd07f610181fd018141c608f833aa0df0bcc31e506d82260622835c303081141a683287528dbb1b741cb506780e601c40f68186a0cb202c3575063896618f2830c4dd0a89417e34f86e8a0bb01dc25187b0a0b701e406d80c0a0b31b2424750578832114a82ac04f013511e623c847b083608427ccc1d501d23e62829c7310e31414616883e30779413e2308066a09b0b441f1872d0f320ef2825c0c900762032824c567036d411e021809aa08b0b9c821c4ad0c7941062ca903f89d2154281ec54d1c8d40ee05980b10c7d3d4e1f181bf1ea540e60e48341027540de2f384449fb310642938fd8a06b068c0d08f96a05740ac3ff819f00960af415d820d1fd619f42e3503383a6083a818c1a50d950d5e290814b06ae396a817c6070c1a19da816c5df0ced40ae1ff840101ce1ffc0cf804b0576026c7f585690cfa406a814c56b0d95409e05d863ca04b0b94185435786960d5c811c425084619da810c3af066d407e2b2848e8ecf1d9c12e4f4f86823d3c39b825aa03b107c221501b880a0ffc3655019825215ac0d950178a42052a80ac2151ece1d9c12d50138cd61af2808c315066d403e25a845aa01b12743d8500b8832148472d500983ba03022dfc5bf041d401e34f86ed0b1e1b92802c02f08be0194801cf5101094006173830a9e131cc47844ff187be0e947f84fff817608227fec0c5005e018a7fdc53b02c93fe637786e29fef15a43654ff581ba0aec1854ff387be3fc618e839a9fdf0f1c0604fed85ca07847cd4e7783c239da7f5c125025a03ec19b4fe980aa110a7d7c1dd1f5d3f9e0a4802708a53f960fa8fe3810a1c6c3ad4fe1883e111a7ebc4b91fad39de1798e769fbf3dcc2634fdd9e4e07d27edc5191fb312d42294fd78dbe3f027eac02f018a3be27e9c32b0f0a1e7c1f24fd1827a3a2c00a4fcf8952133a7e6c2bf0d953f2e1fa86ca9f9314642294fc78832110a7e2c02908893f0e3d88f089f830bcc3204fbf804a09527dec41908b53eee11182549f731c4c0334fb7896e168a7dac67f0cf20e027cbc5cd0d953e260ee8f049f0712dc0604f758dbe0bcc1ef403d807a08ca7b8c0071ecb1c4c0314eff8832111a77cc0851e920a92757cf0100c53a7e3d283e6883f107c20e86769cf3071c3d8481d80c63c043a246d985e61b641ef48198b821b2a40bc6ed0d3e163c37048158fca16ba041c2cf019200e4041477981920b3c01c821504b61da4380871b0ef2021417d817707c239e21b5c1550e890d8e1b1866f06d5002e03b800a810701c4041480d80e23e5a402c05b1df1200602d8efe8ff706f475747f981a23e223fbc56d1d3d1fd60de8f748fe306f47b247ef80e23e0a153c2d5054d019e02b806680c7015c031406980ae01a2032c05700c90586039816084b7016c12d408780e2021a0b1c07302c50596039816488d701dc235426180b6098212fc05b04bd050602c8140827b016409e413f80b204fa09dc059027511a603b846888db01dc236408580e20212044c07101111f9e40687f48fa320343e8478f901a1e3a3a8c8190ea11bf640286fc8ec720143b147b1902a3dc237cc8150df11e9e40a87b08f4b1e9c3d2478b8f4e1e2a3abc7a70ead1d063d387408fcb1fc43f747c98fe21f223aac7f10ea91f8e40087f6882f207420b479b8f361f9a3e0c79b0f811eae3f287fa8ecb1f943b247a98ff21f8a3afc7f90ebd1d8640b87aa8dff205c3b044178f52105a00ac6ff00291bf637e80148df31be400a4f53819a015c7a94ef780b63bda3a2c0f500b21d127cac4a91f293ae603e8eb885d301f41744eab8cf23aaa74ec0511d3939be0748e6e88eb01fc23a409d80f202722f5c67b0bd50cee33f833a88ef01fc23b42af80fa0aba04dc0790135026603c80988be319ec2f845ed8cf617b22f7c67b0bdd142633e8508867319fc19c433d8cfe0cf219bc67f066d1af633c86bc9c8f01ec723417580f605d2742c67f1d093a062108e809f6701247394fb18dda1b2a7d7c2f31e553d4e7a98062835f07440a341ad835e1b240d64fad875a)) (q (ReplayFast.packedGroup 6 0x3ee43df4e839d061152892c4b708a9448e05e80b3041d4486079817d02c5447e35086e2a23b0e9472a511b8a7a05927bdc1cd05be3dea88cc1c301ea050288bc05903961cb288ac4eb222710a433b51118a9e173a887c2d504c144360e48140a083157c23890409e8b3d14358510b840e132c2e8510983fa4402869c39f21a5240e481898911ba04444d84989821a044c49f4903920626240878a44a20f15043eac7d5030d44161cf86caa2071a743704e9189c21a9c33b4db18dea3a4232dc65b0cba36c2880c5670ba1369635083cb1b4943fe27490b70aa143f60e990f0a1f70dfc86350f9836606c4025809ca16317ac2f48055216143de2e48210a1eb0c6c08c833a8a7f15cc29f50f38762025c16250ef876e0f9a875c697218f1bcc35e509ba13621aa85ac07900fa093c163509b80f201f4181824105851d9e3b38066a11f01e473a504b821e3ba280cc3a7066d364605c80ad00fe01e46c84f318ada124a685cd191a1605ec65c48758ab621d278cc1111df33cc41964ecd848a0b0a761c30f021a0cb2425c3ab00f201ec4254da98ab6082a43ac07f00f616342aa484b8ace08140d9484389ba13da416c07f00f615746d448299052210c41681131069210e087810d10e920a641488430222212a760c6931d9936f63498137021e143c76084f69b6313dc6d7c32d1b5b1e2c3e54dab80f2007c00b807b203206b26d4c4e30aad369e03c807d058d369637786e49b4301fc03d84e90b2e15626ccc3030589365e76188209b2719fc84d4d9189aa124a6c6c5730a811c2e38584f699b705fc0bc8cda9aff0ea48634d7d8d921042116cf01027508ae115822d0ced35ee36186bf064619dc116839a9af315c43eb87eb0b6135de03a82cd0e5935d685a83b1013535c62de85a68df3016c10a86f89acb03d47854d6388ee11ec2af812c9a7b0b6c0e687289a73012c699c0dd05660272676c68b0da533760738cd383a60302666c0e7190707540604c659a8a117c6a14c53896e1162512c4a909a123de023806c9033314c0e9820f04123194641881911ee1a7c87448f783a60e0418b83af076607941ef80b705de0bac1cd818d02d60cec0d7828b048e08e412082490056333447b8a2516ea334c30f8aee99a73cf440987a507ce2b12512c6850c32289435688130f4a0f9c5654a258c5a393a47bcb73144a1a2c31686d311ee209430d87a507ce2a9a666c6a30bb6185247bcd611b3232a40a988f690330e041d7867f0ace206240dc81b100d332e274908e9907074c62983810412083c2b383af0cfe074c36c86ca98cb314c1c0831703a608241d7867f041e159c146833b031a0e6c1758fb107bd31867a28e4498a7074c104820f1883159c33c86f1074a1b2a61fcf3b0a8130e625b86e0986f03a406d8cc09863146421286e10c0e1152390c3f303a60cfc18b83810e4230c461b83f30cde0c5c1c08325035e30e4191838f07060e3463281d3015a02c405980c301d2036c1ef8c611882146437580730a161b84296852b0d76083414e8177187a06d42b685610b9e18f42f9844f005601546298c3f1af235c46bd8d7f05aa086424d81c7100930fe0b08c3f0e9a34dc69c8d3d0ede105424d8c678a7a11a2629cced1afa314c69d4c6187be1bac337826f0a3218443704c418a32310261fc0f3187d31061f9838103a602c41ef86eb01b603a405980ad035e30e428586e10a5a14ac35d820d053a05dc61e81b50ada15842e7863d0be6113c01580551882195c6308ccd18c630fc6624c6180ae31846298d971aee363c0e3849d059e412a630cd571a0e34cc6a9849b03860b348254c4180ae3104630816118a61d1c6988d2d0ed60b3478d4c619aea364c6c88d8d059e071c250904a98a7054c8794c419996318c6608c3f82a643ba61ec051025130c6390833f07e619bc18b8381064a06bc61c8323071e0e340e98c31041e083405880c301d2036c0bb83df0dd6146437086bb0eea30f461f8da50cae369a61fc057059e30fc32b8dbd19ba35940e5849d00e23c6261fc2cf19b636ac01782191df130f602b8cd31b5a36a46b18db11b5e3684038802f08c6072c24e82d51ef130c619f90f88e430cfc1f9831707020c940d78c39071e0e0c632866903a61c846188c3301b60824107856718771bc43654c3983a6039c61bc52d041d30c60398c6507e6074c1c683171882083c10680c301d2036c0bb8c31187230dc61d80590386058416687490156127424f8c3d1eea30fa620c3f321e91c861f9833f21ee0cfc6308c6507e6074c107820d0186039c0bb838d062e0c941918381035e3104633872118ae320c0b0803b18a31d2438f80848e43030c16680890e420a94875871904321d0c0b08c5104e6314a633c0c302ee3104633802d00aa021438c87710e86058462b8c511e930b348754161838603d40b04c67815a315620c802a988331540e180f502c21d2438f80888eeb1844137472181861dd43bb87490e4202140168005006e05840e18c410a5604a2630cc6118cb0fcc0e980e121ee083a630c3f321ee0fcc0e9820f041a030c0738177071a0e3c6328c67059a02247a48c60a1f30fcc87bc31721eb14b41c04f659eca1c72879c02f018a03d40e18eaf027943c603e82eb0181318e07880f51959318687582a518c208641398c629e17016478550ef8386) (ReplayFast.packedGroup 6 0x44c27ccee309f149469288a689e6f3cdc79e4e9f9d3e2092942c24505813fce0ba8ff2a3cf479c3725283861e3cda940c113211149fe34f8676a4fb129c26a527b83da07a44ad5279860601b414e522b875248aa8b1d1630d5d49de08b802a9ddb3bb4358527588f6129c24b5217a42e2672939c0bd07bd49c60f688e0968715d45a150838ad210ec841526f86e60d8a936c3a9218549ae07c8122a4d313042d952678dd6483a630c3b718c142463eb9090a4cb009c00e8128a0f741ec35852638762025c90c4c3b8cf230ea7aacf550d5d498634783b70da5497e214847a8dd30f54374507b8ada202440887c50fca41ea92ec0e90365496e37691028dd31a8437452598c3e1aaa92bc62d0c32393a92ac36724a7075c07f8174a4a30edc516524f8f2228e2926c6af249720243c287c5240d49266d684f6a48f03a426a52459e6e1ac2834d06924251e1e3c38ecea487188c2f452118792484288ad11508f549060f6818aa43b189c90e5087a10e14fa91fc62122f948661819218a47b1a2c31686d0a47718b456652398c5a2cea472c113022223928b1d163101114fe26e853ea1af044c86b523780560c94763c4ed0ced13d629f8ec709e948d63d283e491ab044c08888d4a1af07b476790d707d13cfe0878f3ea46719943654ef589b63bd2918c307059148463779210a18719e4861522f8176083a916c21f0bdd48ae18182c8a453188c2f54ef58d0e3bd2913c055092d45a68b48e44a44b10f4911c2510bdd488675d832c99db18b4676521f839e030246dc1110226236a90ec2450be1486e12285eaa4330914164521783d6246290acd451a3216b46a3521383da061285fc1ed0b6642fc0c252118dce1b9434e91d2a41f1a54372520d84860b22905c4a51019482618282c8a40f3b8c27b4fb981a23ee2618c51f186140de02a9036a40b12cc6b1518d818e46328bbc68b22ed34f602d8d3c9e9f0b6c7a74da9839e36a2901c039010d48060e3911a9d2319f474851ff8196021266ec2e519b936f626d8dbc9ae307546b8454789be151a802c0cb200947ce2b091f2a3c715748f151b9893646e22a7c1db0a9d47f60ed919ea36303748d8518f806e463a6b2c56d1ac947ee0e88148a25303fc894477585e21dd28fcc3b71dad3dd60f08f749aeb037c6ba4ccb8ac2332a84fc379213d1fbe06287ee9d430e7c75051dd8dde47728edc31723b542d61d690b4a07b076c81e4ec98dd63b228f7d1ef013a47de00d801d23eb0abc05f8476a3e705bc2aa51f182de154c33a839aa3df02c405982af005211da8f6c4b905da03028f5c4b50a32415a8f4cebd0659479e3378394a3cb081488051e382de470a8f0c31d06c9477e3128eaaa3bb0f2c88f51db87420e527fcc69f1ff147660de91d782aa3e1240ccf0100c90fce1f98818a3ab0c5c1d08396a3a712cc176863ca3a312e40f086df0b49443e10c910ea39f165c09651cd8dda1b928e5c05102552dce30d861f16e547263168af495e70e6c1588ea495df2bcc30c8aeea38f00bc8da51c5842a0b6c12d504781b2411a8e1c4e30aa54706065849f101946fe33b841f237b17740154e4b8d06392c36851bb8832396a8dcc41508d146de2fe912485d3089417451b5818a3d928d9c04108ba10ba2a7c4b10a9e169289bc3ad226d36a60c98da902e918ee10e826e8c7318e405f863a9ec33d840b251b18566013c04c51af809201b28d6c20b1b6208228d5c01d08a546a638e87630465469e2b48508a34b137427a51a38f8a1fac2d95199a33220428c6c03723191c1e38386b0a34314ec2d05191852646428cfc54f02e946768c184d4a33719ec6d84ce980e201dc67451998fca16ca8cbc3e90b661f943d151958b96133a8c9c3fb2209461629b856b2309464614285ea9fbb06f40668fdca307170c8c1518f82fe031c042518d82fe3f928c5c6710a11462629c8537230f15a48c2c4e10a11460e2e486caa3030d043f84fdd82aa3f74031517f8e1e018a8bec5d50bd11cee2c0879b0e7545ee1d0833aa2f3085412d51778c5a17da8bac62d076e33b28b9c7cb0f160cc28b8c0cf059e1ec4785870f000a018a8b7c2191009449e2fa91269e370b5478d481b90363cf28b6c6891e463b3a8b5c16f063a0e5a89cc6a7227145a640487851d9d459e3118446a2cb17542f54f8585b63e128b1c7850661458601787b6a2bf360c0aa8dc6a0bb0b7482e4f659eca02128aec6630cba14328adc0f11d5e1fd2852c4e10ad242928acc6830da1359604b849698bf085489944d789ae1ac2621c1c31ac930d633e9104986730cc6228c2f02f6310a619cc33186a05f462f4c3382fe05e46194eab8d2a3aaa8a4c3a52291455e01a8065085e1d8438851558d360dd486351539ece1c3c12c87b09fa70c3c7e9515187660db262cc15118b135a66b4815502ae340a6b4cd1902a635a28a7c2610e6e050262dcc5b02a231328a6c1551b95433e6478d8702a6351a411d0cf0fd1205640a8822a2970f943d28824a1a30ec486851498ac205bc0d851478f0a0cb28a2c3411ba1450e0aa81571a09450675d87eca27f0f2489ec39f081944ee2b086caa2730c741b65137849e42be8578336a26b04447745051837e4142899c2cf100944c63388675045d44be157912d863a44ae1d18396a253075c7c75127842a0b7412e4fb9898e))) (q (q (ReplayFast.packedGroup 6 0x8840af8a031446284c2b98d8d1e7648ea752c9fb074a0c74752815f26064bd41568a031446284c6c687d926021f1c2f4842b234942ee1cd90bb072d48ee98a868f23f248ec3685315a47a2a7297fc62721f54a8e08892a2a13b4bfc84e522d8c4e4c12110c56d074a48b421e8d9104414c4e17083949d7f0f2475f50b1896211da84ed0b1213a155a988c1111085468e10f91a2a61f15bc372530d83e20fa2985c69f0a354c2600d802908854c1e024829c9d4b4bfc75285eaa1cb19ec2ea90e49b1b13746c652f38b2e332a970c43525e508861d292ff0bd217ac21a822125c14bce31192f30bd54c161568538a60715b400e8093087a49d2980c5d90bae4b8297fc6730bb24b4a97ec4b10b4d4bee23d8492a5f301ec97352f7a48a0e5297ac07b00424b4a979c23b25c14bc60748ef0a5df176411d85eea5db46644fd42ad874a0ab418b811f04920cea156c2ad13c14bae1d292ad072e074c0d852e98c3e28e2973c397073201f492252e580f601f41cc52e3815a02d41078daaa5c30e94922802b02d64b4a156d2e105594b7605985a0a48b0c8c192802a8daf01ec03c81b4855b15ac156924509c620b48f1816f0a12155c08b811d0dae27ea75fc399072e01f43378ebea48b49144fd528da51a146a950c3c9081549162b592a10a120ab41d291990dd614dc34f90b925ba4b4c1868673213217a41188617248a288296ec1951d361252956c1b1036a036c10752a193f60ab427091990dd614da93ad2750929468e17082ae9d7f1bbc1e48ebf073235ee17686e28daf05bc8cc84730dae35ea85ec3951d7219da28dc6ef07921b92156ca23055a138c2b5816f0aae478c25892970a120e9441691a30b4e146c85c810b0a562884969830d21794a5e21c9159883611da85ec6831df142e633d83230bb219da156c2ad1445424613986bc9dc715c48488e3e855b4b8415644819dc61502156c2ad144215ac33d83a50d9642f408e886b248642e2156ca17090215ac1d2867b0d521b2c37b929713f615ac1568494902b15d440a91589e6f1a9413585d50c461852156c09300f20ab49218f3715214a5e2b583a50ae61a0c3578809100e1e143eb8e490daa0ecc772854102be0e5c33a867325b93b9626c86631dc9452e8a586d2a48715ac33885d90bae49dc284522d8bd24ab42f842ad80f215ac94a90d3032a48b428482ad1c8542f628486b7217947c62ea9242a3df18542a7c4b708a512061d2807f090212c42a785a5234702ec0f08ebe89030c9c24051998cf64472843c5751c953b967728508a0f7057c2a250698786434c35392a0a0c7189435e4a1d8c4a43aa504c31d07aa0e5a29fc31d07aa0e52240ca1920d228748cc8481142e48442158a0312fe27dc4f98113098207b48d1448193f6466450e841b0cf641a403f8467090211f421e8a171406288c29f928f025625fc4fb802b0226130419185d91ab215d450484e90cee1a649268a209a47137483d453f9406288c4fb8a13098215cc848853e89eb137427a4a1da0d2466450e9063140647bc5104a1d93f6285c843919920d2157c5018a2323e2288491f8639143a18b48fa897f022627cc0f68127041a348a8f8ca0323df4a4c4bf5087a33241a42338a23140625fc0899086a33341a474d856123e24a5c8f7506994323a6c8cc8a1725c215742718509021648448f1855302be418c4bf9069159e42fc2608af8a0d31424085906913e546668cc8a18a54f434c1e192a6a3334664970c43913f546668cc8a21247e42da779c5751de5466650c8e9b23c6157494789fb142e157427184390a12288c4bf868302464b2402585f1092e23d430b84bb03d6466435652df8ae648f2831d23f20c54ace3e887d8a5331bac94c50638dd61a5490786e107ae418a908c39f24221bbc95952dd8a1217bc2f4810b0462185c96dceed066135ee6bd802aa5b3012c04c4f37861e10e484c85e90462185c79b522193da3b0c47a521383d60612834d21320d248843a94b438ae62d0a3c3c10d03d21e1a96bc56901264b5621d8496a5a70e6c1cb82eb055d4b462be8b46a3d30c3c08691e903114b3e2ec823b0bd5488632e9220a59b1a8c33b52cb81a6317a964c55d09c64b1e02a92c580a2142284aceef02be4252961c679063a1a6c33b522da45a0aba960c3df07293ab67568f3ca57f0c741ce4fd3876e3f4a94fc2f7253d3bc62b68ef0833b067416352bd822213da916c5d924594aee02a8446a573044492650879426421c50b52b7804a0aba95ac0db0131242e087890a9fe705d47f98398a5670f248f34daf9b5e13ea958c69b06ea0d9230ec61d255f1abc40787e30bed42362f885eb087a423294bc3a50abe4a3c238816f23e2154c33886751d4a0e5c2f78483087a06cc94b90fca55b19cc75252ab863a4aa63528368a493136c9248ecea507044446b4e45a506391294bc08d252d4a9e17491e0a5430ba495052a58102062a951cdaf22694a861b991e0a53f07941f4529d8f961d040ac529b86ee1af294cc6950dc147de187832aa3e315841d291f0a227109c88951f5873e430a8f7d1f523ee47bc1d2816f252f04a40da5295873e0c741e18396a3eb009401391f4a527044c926c65b24991e1e1db8786a52310a42ef51a3a34613ea947c4ef02e6154a946c66f1d414a2e2538476a5130f5435086e4a50f) (ReplayFast.packedGroup 6 0x272623e84d0933f272446f81f1133d509607081d1041d508e2ea86210bd54ab695681d103614e5e07f9396a8430114094541f81c2083aa0ec14d029602bca0dc01900d95066257842108b5505e20d90b0a45317549144633894a18caa0acfa10531504e2ad858d0aa550460ee814ca81f0e7c2a985570962106c73f92e6a81b15748e7540b80aa0952809c37d0492502c19b86c3202617aaa05c6730bd5436e08f90da885319c42a98557085242c23efc58102c61bec3ef5405874e5012a04c3a704925012a03ca1d06fe189c8aa8e4105353b9e1b78ee6a80b0dbc8084ed780aa4e4275bc56f1d6e0f9a6cbc68f1b2e3b5aa01c3a5072e19a488e4f0d839e01ec0748f0ca063069c8184015882a010400a4f7980ae3de2a00c6050b454ffe07981bb02c54da607285b926d134060ab81551a01470e2ae91c2a7fb1bbc9fdc3ab27f319f4814530f87664c3a9fbc0cf00cd1b76337866d02de424c1d286dca29b361c8a68c8ea7eb1aa429b53f382263b3a793c30f1df1143626d850c83e703340f98f2700c94fc63168e2aa7df05441f34c7982a6054463c53ed8ce619ac1b453eb8aba1b2a385c70b0d554f9e8c585ee8e07085438191c4a4330ea490c535582a24f9a950c6ef25414d2604b9354a40715849a4509d875e42728f2c6f523c903260649202a41f1bac9074d698ab635a29a7c561269d4e4e1d09392a7d303dc8fd515380b6454a3c0c0590f0143561d590d4a09b06fc82653e7837a4e3a9f2c45f006a01929f1c76d0e2a018c003825c988701cc62153e1860e0bfc06053cd8dda156c9e653df8bb6114a907c6950dc20bcc90753d994ee159437693d913da1b1c83953dd808a01b2862c3ad21894f6e34e86370dc54f66365867b15314f5e1d686caa7ab014c22153d38dc60bb46bd8399020a05d277cc10d1df14f462048ccd85ce33329e7c3cf079a03029e6c58d0ba14a861cf92a0a463022c91853cb809e014c0d653c980f201fc24a53c780f601fc2ab53c5a16e397c24753c382860da29bbd36b26ed4f0621c85e8a5f31d1c39a91189fe30e9403d807d016a02dc7f892f8a77f17549dec6a504d647ba04ec0d901394eee2eb84370bd1315e0ab815118ad4ee6131822ea76f1bec388460f8c1e19da9dac3ab040a4122975d24525d54ece07282a0957b10fc55e52eb8ad64bac01553b18bb208f42f553af81fa06d29d6c0b1245d4eae0db81b301f230f29d4c05302514e9e0e981aca74b00ac0b592e6a38300ec8e050658d4e419272cc2531cb135a62c4812c98b335a46398c5918914e8e21c8496a74310dc9cfc4e50a113b1e3518ec6a73b01ec03e839aa7371b0c0db539180fe4e429ccc1e1072d4d3e0b6934e8f731ee42aa44d3815e134a9cbc1d702914e5602a85e8a3ff00ec8ff5393862e0ce29c8c41b00554e3e078813c88eb109c23a538d86d20d940ee8148a66b02bc99a4e59875e39629c5d2fd0aad4e2625a8454868b1a3c1a2538788e6123a9c2d0b10aad4dfe0b48552a5d7045c0b592ea9cb339649b7937ea7071a949b58676a7030b8c30a537f822a0ce29bec41926dd4dee1b49379820619da9bbc6a71d8d4dd62f58673066d4dce2f586730bae176419d9371822a00aa9b7c319063600aa55ec3af086e2af29b5c31f26d54db605880b30c854d4e2749352a6d70c8401553698956133a726c6831c9945c602d9170957b047c9b34ab5956a15c455e5367a1ea0cec18c802aa6cb047c19e53638d4e13b41908676a6c3137c2be8690a6bf025c798531ba63625442be894a92b325644a7c571129d4d7634d9358a6b703ec07e8676a6b30c841b2535783aa169a9aac56d09294d4e2b08550a6a3022c0d9534f89de154a8f3c3b1012e09141634fef82be0e3c2a1856f23cd39fe1e28fee88df39d423c846f1cfd4cee00f933aa69b1a8c30a534b94da247409b8ab2a69305bc2ab5347816202bc1ef53458ace0e947d853438832115a9a0c2a111ee0a6a287c68d0a1d3ad62be8eb49b271bd46c9533f85ca0f7a99ec3b707c93ad626f8eb4a677005c09486d6a67316348494ccb8b12332a99bc27706d11a4e26f8692987f1a342be84df187e1b4299ac0b30b514cce6208220a663159c61d4d7b87ae35ec1ca532f89961324060532d89ca47ba8dec6a30cee1b562ed91bc8a1f1f3472484df0afa143c36a812f22a115062be8540a12b10cc28445419012201c3eb8e49212a1502995c239048e00aa994c4eb21cd4c9e7a584c6a5671e9c38c46938d2604dc9598540a64b1a3426f857d187e1b52584c57d16114c8e375920f262a1682990c30f02220cb2865d0cb0da94c7e19292d2a63b01447df4a1d86fe2872110c2211431208e41185b0a63715cc2ba8948a6330dfc20553178f0a1cf298ac6eb1d9212e490753058036009409452b3a566143a980c4b3222611ea278c02909e14bd608584faa5db408c22d52e18166169a726ce4d0d5d48ee25c85a09ff31bbc7fc85a10dcd48b6081814a89a702f4269506589d619da6c6c5730d0641943ec88211b1a3bbc0af83b323a9427608d825306753cee35e86990a65088698282210de64bb275bc3b324cd3a9602781b4855b137c2b88eb68443088498286eb25d9088615683a5245a3a942b0816f04424272752d22d142e3a944fd85d50ada4c0c2f48d9125c13a9675289fb055a)) (q (ReplayFast.packedGroup 6 0x54b6308850b0052116e25b845a829f07740a7552b8066541aa94c0e71f4d549e24d841508d5549688c952184fe32e288cc0e11966548488c8e7311ee32d400e802d1962086489285f31e36548e3b486ff04655486663877f198a1934a765505852632e26b8c5191ae1446625b80e100fa43f41768cbb01823e9c16d81cf195632b41a091190e723bec8bc9504a23344642858e73003a153aa8fc64f198d547628c8cc284c3072402c8341229e1ca4792876b002209828a7c00d001e453aa8dc075043244caa8cc34104c21cdc88c5517998e02c424f84a5094633046618cbf1d3616247365515aa1a07e29bcc10126f1544e10b82d504b954467eb8cc6aa1f0fc47ba550d82aa542e0a38caaaa130b3415254ab893e33022d4d4ab0b51541e65c827319615416a6e8cb0aa07004412e550181c60302a7fc1bf05a21ec2a7ec07505ae1ca2a7dc0a1014e126c24e849f197e330c663807f28323334a6b8cb69f270b3c16a8cb71f2632d2a7cc0a1014e30dc073849b093a127c65b8cbf1986331ca6b9418a1db107c87654f783be0522a7ac77f198953ce01994eea9e30a5465b54ef81a2019aa76ccb729d70a4465c54e986a632e2a73c1cf195d53961a68cb8a9c702cc17582b1061545be03a916ea9c301d40398cb5072232b2a6fc5f50ece26caa6ec28b1971536e66085f3059e1d9c766805d05ee1c9424f849d198e330ca6b8caf01da39dc65d91811956149c74047678006003c3b354d78be6075425a86110bfa32cc66282cf1d9a535c7cc80c119820384617846329aa536603b849b0e49535e3088cb3059e17cc1768cb500ea08644028e6f1982126ca6ad46b197d534e1398cb8a9a30a0465c4d0b8372342c65781af01fe053465681c70a3a330a685c1bb21c232b23bfc29719711dee3bd83e3037e1dfa66accd51a15533e28f85170ced25de31d82a292170e8c485497191ca251a473c8e7299e25dc0888970a99f043408789da91cf23b4468811311cd4dfe2b0937ea99b15b424754cba2be32228a2c04b025526de029812a93670b7439249918b9614e24c5c04f136d242e74b81d90729237e46f89b30222262a472c8e5121626426e1cd6f228a370a3dcc5a50f720302a64c0e527b9531e00d8029088d531627092cca983047ca6054c384d60a82a60c3af0ad61b5aa5fc249245152f603f807d00f60e641ce86c90cea155aa5dc4dd021e13daa5cc56908724f22a5bc5671f6152d603f807909251ee605c80b500fe01ec3dc54b388c611846a854b180f201f436182c69b0337140aa8d80a95f01f403d831d1d2d52b605b80ad06153b3605680b7295a3b346cc830aa95b231403e807b0c2e486c3398e969d9b2314435807900fa3b32a55c5a72953156c2ab54a7892227eaa52c07d00f60f5495f54a382f607d2a50c507088d366603c807d10d60ea46cc506b875241aaa4fc07d00f60e8c1cc549d873e0e6296ac5b91cd942b603e807b074242b28c5d0b71cbe124a7b6c5690872462c84c42ff811e0e8c16382c9055603ac96a802a82d30ec404b816d02d200ac17f8f6d21e5526e1d1949705564bdaa4cc4330b924e1aa4bc02b02e64b9a17fc2ff27c211c42a88f9b0925162e238858b0aa1488e21f9222a92b0b1c06e809aa927176411e9098a3c710e46b29349094e478c92f8245213152461c98676a3c710e46b280970746478c0b78e6f0365520e7a887ee91f7117ca4148d391f6243408988d2a91f19ec33c826b0c51523633c867d0a69522e30c8a5ca91303c40e5813ca90f03440678c04a90b3e2c30a421b842a086c1954f238d123c8c8fb543988fe037ca1c477998122fac5d4877917f1520e60f948180aa26daa3fc2dd059e302aa3ec21528f70b3c12e5479851a2e42a3bc48920a951d638d8084a8e703449f254718cd21b1c9ce546f80923bfa4dbc67b0cfa3bfa4c7c9b70222263a6cbc3b71b2d4c6e06e81b692b34c6c4ac8960a8db1a941b64e139bea36241a08e129f1b073c7c6531583aa073c94652a187924c549338ec9073e1bbc95053d1872640f485e52a1a7a24a82814c67d076240a2a35c5191d0151a69ad802aa8cf1bbc1d483cb20d551961558e969f8b006c7e25463819e3d9aa30c95b0baa188c90d88f0a8bf03841055377a6ee00aa666c4b919994a6e34d929aa733076c9cc545d819e034c06b8c76a8b716b40fb545980ae033c16680aaa8af00a4010801b074a4bda3bec77d1ecd4fae33e93ea9fdb4a647f68ec8a8ab156c2b38174a89f1b24162409d80860272a22c4b91f013356a27944519a9514e07c80fd0aa551462b58508a0230dc4808544f82fe3352667c17f02f2333aa26c0c500cd512e31c863d09721b92a24c4a908b1511e37793cf0dc93676331851099c30dcc2034cd799ae05f40bc8ce099af335c0bf8d9c9a1b34340bd8d1a99ab337c0bc8cd4a88b05f46cd51a9807246a406454438066019282ed05d0eb11dfe0fb875f0efd51060128122a87f03d409e543d81ea058a8acc47d22b150ee29d81748efb1df417d5439894e1342783c2d11e0d50de16d87b0a86b00bc0325433815e02f426854318206053a8acc4a722b150b637a91049a030064a164c5783be0532623cd0118ae311aa17c6fb0eb51dce10b8772a85b009c2224c358dea158c61a542b873e1042a14c1511971509e2f9821504b9) (q (ReplayFast.packedGroup 6 0x47ac22985fd197a104c8d98cc485f70b9c7954259a9ea3f6c2108419197a0964660849108ba247a12ccfdb0832028c21084b50a3216e49b485a10abe1252051c0a3198618ec61780bd015e01b400e8fc8814718ec617825909a633041da82fb196606e405e80af093a23dc0368cb1003a012422a8cbd0be611740518c5f29e118ee12c84d319820ed417d8cb3017a117c2318cbd198a168c82b91eb0be617f428585211986331c6558f7d29be0b741308c4319760764656425989a6330412c849b197e1274a358cc284b31c9461784d3198218ec65788191976078466185ad076a096405182fb196606e405e80af11ee01b4658801d0092085462f8453197a201465b82dd052a331c6628f870e7120662698cc1076a09643928c2f017a02bc40c8cab0a420dac229481985f632cc2698cc1076a028c0dc82db1f3d028e2698cc1076a0bec65980bd00ee01cc0518cbf195a10840eb81d9195632ec130850b08a51c9631d8caf09a633041da82fb19661c940398003001a32b40eb81d9195632ec0aa881920711c962698cc10e4a26ce3288cc48e4b18ec65784d319820ed417d8cb3017a26cc66385fd0b4632f439282db1976078488d8cc327ca16b47ef472589a633041da825905f632cc0dc87249367134c66083b504b20bec65981b9136518ee2698cc1076a096417d8cb3037244640e781d3185e32b465d807305b61c921dac0d101aa0ed212cc5f304b218ec6174f8788420bec65982db197607640f092048e73134c66082fb1966016c0dc80bb197e105426387bf0f761eb43d891b305aa0b3c6588cb5196e087c15882ae8c7702f4057845506d7007403642598be606e405e825908aa42dc20c8cbf197a01dc39c425985f632cc16d82591976446c31d836a8e7300d47bc44d38e7232dc26994eb185d3c461a091c48e7302bc17d8cb3059e134c617806d11ee00740168cb1042a1ce4a91825c8e7317cc72f44d385f632cc02d81b909a6331439c8cbb03a607740ec81e1223632bc6558cad18c6330c06680731efa3c4474587f51972142c14991bb196e32f416780350f6d3c462698cc50e7232ec0f08cc3223607640e98caf019a3df4656807305f632cc02d81b90e2a3d9c6588f1101553df625284a1198e3df465f4f1185f632cc1678f109efb10848db47398e7232ac2698cc5017a551a39cc0bd015e1ce40aa87459ed632ba39cc2fb19660d0416d84d3198a1ce43a28caf019a460480a8f7c8e731ce477d82fb19660d042698cc503723e148e280cf1efb32c4788c289196d134e26980cd1efa32ba31dcf0100d5134e17d8cb31ff6330c26981b9173e18ec65f80771e22537c663911b197634f43b58f87195614842a7802706ae32e27c3c2db0682200412d85f300223e1c629511b83a60774657815519553c4631d8cbf00ee0bec6598ffb1986134c0dc80bd016a2e7c8bf8cc722363c440318cbd005a415c20c8e630d46145c30391d7a48a19da88dc07705f632cc0dc870f0e261d0c69e8cbb03ba07646558cad18c6446a31dc4211ff602f47408e9b02e2358a269c0bd015e02847fd8cc3094232fc2698461139232f2269c0a11ff6330c31d870f094232fc2108067005a00d465e8e8108fa43642694ffb85f632cc0dc81df03c2075465591d7197518ee38087430e6202a417d8cb30c7617cc12e825f00223fec65583411976074c0f08caf19861fd4250850b1d0232fa7fdc1b9017a075c0ef8cad1986128465f84210e0b3fec23d463b8e62028417d8cb303721c1465d863b1986077c0ea8cab23af475c657470583a607740ec81e1195e32ac6318cc30fea12842859419197d18ee25090b7197d0bee0dc82fb0c7632bca9281cf03aa074c6178cad198632eca6f8073198e32e4140827904e6331465b8cb1019e0b4401987051982539c7bc84a1197e184485b54e788c232f43088e628e0b118caa4463baa820bec0aa94df1956331c65c828104f2331465b865719821844290944885f754ec17d857b81a6033c1daccaf2a4a30ba17dccb904fe15ec65d82d1185e18ec38b87052a8a330c38980572a9a1d0c3989539195e0ed417d457baa9a1cc4a7381b903ba07646558c632a7e04f4663952d0ee90ed60dc81d1039e074c3a28cab195a318c65d83b5027a01cc0b2857b0e51553638795410c7754eca7380bb019e3d9c658863b2a971844a9f8cc6a9cf534c65894e72a751d160e881cf19561d1465654e7aa4230bc019833f019e018c387873106d632e41a98cab103a54e4a738cac86d7074c0ee81d9195e0dac6555549893a3de2a78d4f1198955160f081d52a7232baa6fd4d529be3314aa48caf2a8a32e2aa4c0bd29aa537c66281551956551e65c86bb0a42415c22985370a6a108caa1c5630a1154d62f98458a9bf06e405e80af2a6a32cc16e85f529be32ac0aa8caf039e074c6568cbb00e60d0440080d12a85537e16e81b903a232bc066954729bd54d6a9a8cb8a9ab129425194d51985551e2308463197a402c6605545817a02bc1498cb70c9e550e7b58cc0aa835484617553f997209e41408cb72a7b1934662553baa6e32daa9cd5372a710dae1b58cacaa7332dc3becc2f19760f8c16880cd29a61df4658553784f232e2a9ac2792a6154aea958f62aa67415c65e517f80ae0b742fa88050f62001c8bf55318c9a32daa97c0d11ef1) (ReplayFast.packedGroup 6 0x148e66285fd198d134e21285ee880310648db43f5aa0a331217dc2fb185d0ed609e80a30292051c293833f1ef6330a17dc0cd195e15ec65b83b51982028c65c84011e25096607582fa81533e1465940a18152028c05082e71f3502a609e8021002e008c7668cc50bfa3a0a050ccaf185e32dc0508cb30152096461740a9995e30bc0508cb309321b7c3088fc08143055405080a7015204f405187f1230232e419f8cbb1eea0f841fa84d318c632b429185ab2a2a3f5c3af85f327c5148e36f80a70932169c8e8850b0a763d843fa44d3973e0e3c26991d10a924412269d3b51fae40f4817438585e20bcc659918119750b863ca905084bf1b7c99a425982aa1df209ec2e1027a552c659413d8a4632ac013813d03963f6c661413d804e007c00c85231956097c1a08cbb070a0b842f9813d04b2028c65c84d3196e0fc49228f9d19820ed48b78cb5072232b4084807309da201410a8cb129c6114a269c2e109a6181c30684b7004e006400f8025173e48dc22944d3998e193466282e10c0217e466380270032007c0128b9f0c9e330491b8e5a84b30b941758cb7196a15ec8b7413d827a30bc12f85231956134c12c8cbb068254846594259827a30bc24c8027003e028c12c80c105e6545c6638e5b2955096607282591982127466144d3827a30bca928caf05c217cc2918cab003250a4036829104fe0a2c07294d5196e32cc6588cc109a6331a09ec49905c2097c19f85231956009c00c801f004a028c5cf813d02aa53546578cc70eea18343038cb3068232ec17980c1246e53e209ec0a1014e126417085f30a4632ac1c280ef004e114c285813d1d164f8c659861129aa331a3c0ccbb21e232d2170c02705c21152034ce8b0e2a01a21fec64f2a210b8612f833f0a4632ac1c280ef004e006401280bf0166126425a84af095209bc6618cbf198232cc0e58077076a0d0465d8cb905c23c2c22b806d07e630bc0aa8cae85c3009c285845684bf148c655838501de009c1708499096a12bc2548cc3197e33040e58077076a3c94285845705c212d46618523195612640e584a919820ed41c284af197e01dc02c872d1df612dc66385f30c963314302825f19650b8600c878119820b8472e8c2e85c30b8465b87811982009c22984ed0a1611542918cab01de028c5cf85191986072c0a08e8b0f52055465c8caf186e172c78984cf04160ff42018e548f5315ec2f9852319560e145cf93e31966183c3088105198e32b42528c4285c31e04660802708a6007c05182e101d63e7417d95168f03009c229951d076a009c22a85f308a613b4285852319560e140778b9f039612747928073229e32b465981050c1d1ce6a008cc48e6f1d9c40042e18a4632ac07780270e720b8c17282e1196632ec65a845308aa142c2f9910d0e6e443a39cc52319560e140778027003e028c5cf80c11f3a540406180e7198230bc6578155037a04ec3c08e8b00e6000c38a8cad00ca041408384631d123312382d5371965190e0738caf02aa3c0a309c34104b5148e29180bf014616a62908fe68a47007c05187390182148c6578c370c86331ca94864f196d148e3218cc71e5603fc65681bb0a4632fc00f80a30e72030406186131966016c039838501de009c05587490e09161e29d847a8a471ce401384530b521b343218cc70946007c05187390182030c3098cb300b603fc656807302020e1428585231986071c29e80ab0f52161a2d4c643198e128c00f80a30e72030406186131966016c07f8cad00e604041c280ef0b52148c6858cc28b53190c66384a308ce007c05187390182030c3098cb301fe32b4081838501de3df42d48cc28c87190c39c863e9efb016c0398d0b838e342a321c01f01461ce406080c30c8632ec3098cb300b603fc656807302060e1407780270dbe330c0e38f9f197e1284685c0ab0e92480239cc739076a3e4a39cc64319761ce465c834f1a151ce625780ff195a01cc1c284990c2632cc02d80ab0e9203bc65f9201096a330a321c0ff195a03bc7be87390e923f2425c84b30c853f267be810302022e7c817863d1ef93e7e23d84770abe154a39cc1011efa03fc65681c500e60e143098cb300b63e7c05584990eda0ecc012863d0be63c6c39c4f9f803e028c06183b5018212b46604f7d803e028c7be80c3076a03047c9c4a919811ce639c8cb49efb3df42908f87804e115a7bec5f3198e03fc65681c50766184c6598101070a009439c8cb522de3cae08080ff004e129424f8cc31982148c72d4739a2560aba309d4e9020604040128b9f04de183e30586130ced0e161c2860f198e0b4ca9d46439986480465f460f896e183a1afc32101fe0d7c1ce460f803e0b2c1c2802700322e7c92286430c7a18243074643870a0b2c01281070c22190a1ced12b05d20e72321c26f0c860f5489792be870b027c16580ef004e006400f80a319660b7416d82cf05aa331c65d8cb7196a1ce466e80c12a0232bc617924507220e146568af31962438c31e8cc31e56040c2778cab08f6055465f8f67276e4802795cb9f205d206628590568e7332cc16e84b7198d1c9616e8cc7014612b47c9463b893e128c6608cbf00fe3e722d0c49f05be1ca2269c2cf01a606f410a825d0ed21db477d87610f52134c661849d222e16b403b8cbf1d023a6c285853b0b01134e25b851921be))))) (q (q (q (ReplayFast.packedGroup 6 0x3618b917a800f001c659800d05f61c5c6558773185e055465780e7045a32da006c0a9027a1c3c3b887171956070c656800d000e32cca708011196e0e4465a8f492a0d02a600680071966538417d80c30ee654ac61740078ee630bc0038cb1042a0bec061800d02761c3c380825b02661dc40548cb72a1232d412e8717195653841c89153038632b2099c0071962085409d870f0e02096c00682fb01861dcc6178057026653843d8413b800e32c410a8773185e00cc006871719560bec06180b3173e018c0338155197232bc61b80e70e6e118c65b8cbd198a04ec82b84190b46142c28b85f31d1244cc390914e800f0bec38b8cab0ee630bc0038155195e30dc0738cb719720a343be4007815232dc00694e1000e0bec38b8cab037a32bc61b81cb1986003432b864f0a460ff209dc2fb0e2e32ac0de8caf186e072c6618773185e117c09d413d85f61c5c65581bd195e30dc0e58cc301861dcc61793e5027747ac65e4007815232dc38b8cab05f6030c0598773185e015c39487b722e21dac003850b2a6a0972054c00d29c2004638b8cab05f6039c65781bd018602cc3b98c2f00ae1edc00280351e16206465e400d8e2e32ac17d80c30ee630bc65d81c9001a32dc0738caf02aa02a4a9d800d85f6030c3b98c2f00ae1c5c6558cbb03920034394876b0e6a1ec4387813b0166003c65e813d19660d0440086130be60044886850b1f7904f609d8717195632ec0e48773185e015c17d80c3001a1ec4387800f197a089401680331962087417d80ad027a3152112c13b0e2e32ac65d81c90ee630bc02b82fb018600343d8870f001e32f409e80a30f6e543465782e1186d003e3b98c2f006a0892006c13b19761c5c655813d00ea01dc001800f196a32fc0068cb1043e3b5c65e82250e1e1c0430994d31965089617d80c30ee630bc09e80a30e6e018c61b83b4801b01dc65f800d0e2e32ac65d822519660d048e2876d1d1644342858e80844b0bec65d813b044a32bc116c3f5186d08963b98c2f00e632b403b8cbf001a000c38b8cab03920bec061813d014605541f18f531ece05dc387871523fa1e4c398875f19861fd4a8a8575077d04ee38b8cab1976072417d80c30ee630bc09e833f0a4e32cc1a4807500ee003465a8cbf044a08b465e8ed719620d5461b8caf02aa04ea1aac2fb001a000c19f8717195602cc170870f0e62206488642e18ee630bc17d80c3016617d4033413b82763c047b3422d86920034001833f0e2e32ac0e482fb01861dcc61782e1196e03ac0738cc1195e117c0aa822d00c90b861a4800d067e1c5c65581c905f61dcc61783f5186e32bc0aa82e102750d2619f87171956072417d80c30ee630bc02b87b10e1e0d541a4873719790d5617d80c30ee630bc02b8cc1186e03ac657904d196d0d2638b8cab03921dcc61782fb018602cc056813d173e32e41a483550b0a32c40198f790beb118c39c4585843a43b2293c717195632ec0e482fb01861dcc6178f85067e1c5c6558cbb03920bec06180b30ee630bc0aa8caf186e149ca9980350e6e117c7bc870f001e15ee380825a8a4f1c5c12b9138870b16b42c242fb85f60e1438b8cab039232ec0e18cad00f6072c6618e77198e149c3278cc0870b0e1465a807d0a4e330417d80a30af60304176951e8af7149c66082fb096e547a1c2c38505f617d465982cf0ee630bc2bd8057043235dc3bb82a48e6f00d422f94ee8a4f12a43b98c2f05f617d4659857b01461d1439b90f1196a1d942f98e63197a00d429387b50e261dac03181331ded149e25487650be611542098527197e0e1423547658952028c3a2873721e232d42fa8cb304320bec1678f1b0ed23c7c15247458a4e32fc03b84a9070a0bec2fa8cb3059e15ec051876522de1d143c0476585f617d465982cf0af6149c65f80770ee630bc02b83850e5e1dbc25485f308aa104c2354745870a0bec2fa8cb3059e15ec09e80a30f52200239bccbb039a06fc6618e6f195d149e85b85f30bea0bec2938cbb070a32cc167857b1d02142c13085211955149e21084a9070a0bec2fa8cb30af6028c8788cb51cb642dc2f9951b0a4251ac65581cb19850e1638b8cab09320bec3b98c2f014653546638527198612742508cc1197e3c3c1c287448a4f535466387171956029c17d857b0ee647ac28c8cbd0a4e330405094d718a5149e3b98c2f006a029c17d85f51966126c22f94ef197e1c3c29394188e2f04f40518f8e82670cfc09e80a30266542a382c4a7139117d62fa82f1198e0beca68953c8beb17d466080a3095203040118ecd198a181472f45f585f60fd617b94d10ece331217dccb705f60fd21dad50d195d08ce10a803329de08cc3b2871685f71c1417d8ecd014617d43ca8cc685f7310c6638ecd0ee630bc0518c6319660b746858f91018232d417d82e500ea3c6c65d876d0ed61e5c69e83b5195607241a094d50e6d34f63b98c2f08c232f48f594d51a7a330a631cc43198e0b8c76680a318c5342e76680a3017e318e7ce864b1981310e76680a30f2b0b9c7c1477f85a61ca23b9d4ed0ee6331c3bf953c8ee71dfc6628ecd0f2a330407280a3095203042bd9525195e0bb41798cb519760f8ca6e877319611ea619f83412a151e563bf877d8cae33123b3c657196d149e25d82cf0af6015c2f994d90ece32fc3d894db093e) (ReplayFast.packedGroup 6 0x1fac3f48e490fda299c51f86d10d163df2368c7510776296c0f588230da229542b7855f025a057c52f81850216043c8528a488fdb1fb440586831d513d4e1dd8a5b1e8b241c0f58f378b66130451c4ea9a4b228e26ebc4c50776142c2cf853309c615746eb84b50b4d375e1dd850b0b3e076ca35855690fb375c35d8dc8898b1464528426d84da08ba1ddc4c50776241a262c4c50a5a299a1ddc4c514ce3aa41bb8a2d10fa26341dd856f14a236f42978a489d533aa42628a670de21af43138a5e9d5313145338699098a299c1dd869721b921f62b384c514ce1bc433c86cb0762278243dc26704d618f2397c5651f611c263508a09063a0f5492a44c593c2131453486ed1f2a297a262d2e91e8a0eec2b78e4b0c5a299440d862b0d9a28cc9288f3714bd12f6740848e88d7175484c43bb947e3e6c3848a5f13c204fc53286510c8e1bb453486f114ce1a0c37a8a330b5621ec43e8a391f8212f42628a4924b2495c7258809101e0ecc1dd925107721f143eb87e31eae1cbc18e87b30f3644ac0af8ea90b024694830842d08d53aa6754842b1f791c264f08a5f1f361bb453486f114ce1a0c3618a3925d23f045248f5324b2263440780970e1204fc1228a65059218b417b86589f9310ac97a4fc18de2299c97489e114be1bb45348683027e091453290990c5a174c9574fbd827e091453285ef0ba645da7a9ca391f361bc453386ed14d21a0c92c88090f8a1d4437a8a330d82172448381e91ea53e6e52f89e11f2b28fc33d8f789f2709ac9374f858d2e17543109423212247ba7c1c62d1efb28745324f459e8a297a385c10f0e153d1633d89e11e8a36c27bdc67b1ca53de62b290729ea7043c27b884309f6136452a842b0aa6125c0af808103053d26256813a9e8b159451f4ef5821e3bd22f6c23b0bd911be047846e9e730ea418192849e57334c72083949e37044c0c24f0f8882111c0278e749b9f18b45be4d819b02321a6c5cdcf1b1605546494f038abe11cc21a84949e0301c402b80c522c13bde25684d49dcf1da438d80c89da3141c6574e6f80a65282731c371024d39762ea92cc9ca3039c1074e0583d635de09b8b729a7b36fc6b9815518f9342e14c8cd385de09ba663c6b70d9533161e48cb19962146a0adc05900ae056a661c2250c2933062b58cbf874a06da56ac45d15a932f61848410997706f40fa4cb98dbe511265bc51d18ad266e0868111133532d634e8591196718d43704cb18dde102c2048ccd0dc532be0299265088d32b68118452995702c47ff4c83804a00a4984908d088d32060298fe098cf0cd461e49058c4a4a6a46fc8df18ce043c089890498cf25040868a4698c71a743724c558942319a3dbc057059e1eda628c37d2189310e840824f0bdd30de1d6824f26cd30be07c8174973f036c04dc04b01352dce0868159262e3b3a577d02308ad272633f936f0ced208e2b9882293672dcc57748018cca36c23facc811c0e117c70247a98076031c0bd8c5102c517b684085ec8f2f51547d8424d823609323c9c11b00191e061e1929501fe0dcc1b3477fa3ee3b44930477d875a4dbc19d47778876469a3b9c6c1092d1dc61d3940500a23b9a3b5c1e91e891d9635881590e7e2042392c7250ec91d9e1d690a88ecb1a0c5b04745875a090480847258e4a2d521b7c3a7062a50141b78f3908110936126800c8e730f2c80347258dda1a1c3448b451522163c9444721804e007409147178e2e26bc0868a428e2f043c088898680ff01fc2588c828c8736146a28153191918ee0e7945e8beb1b2420545858dea0eac84b45418de64554958827d0811149e0e7820a8a470b548b743fd875a0c6c08a90a887eb19fc9eb4355863a0d521dfc4df0a810ed61d7907086ab0e94849920327324bf21a4c24d02420cea17dc02b1c8610cca2842e181be0262116c3a527f10896339866b06c908763649019067a03ec02581ab013615a4092413f848a48a209ec49d039a1ec209dc2f319a502a60938c58814f034c3bf40a387561032004c49d019614f40b1874d0e921dbc38f846900120212050c6c1273500460ec93a6801f03548064007874e3b9a002c005196654dc0034005997200143928cc1059e32dc14989b2800f32dc00282d119760b3465a82d3198e0b3c65994e51ca1001617d8007000a30dca7d849d2a390016003877301420bec076800f197e32bc38b8cab185e028c65980050e1e1cc43808e81216e142c2f995030fe9003e38b8cab0ee6128c2508010800b32bc0518cb30e2e32ac3b98c2f02aa028417d80ed0152030c031800f000a32f473191bb0be6142c9f18e8b0fe9028ea83871719561dcc6178155014232dc17d80c31ece1c3c3b880a31e9232d2051c0a1196e02a47208e510c0a54f466340a18152001c053871719560bec06180b10ee630bc05180eb01ce18ec6608caf198e12740508155198632cc65c950f1f0a32ea054c007014e1c5c65582fb01861dcc617833f015232cc3218007067e02a4659813b093a330c25d82fb0ee603b428c94fa82771c5c65582fb0ee630bc6608c3701d632bc3f88cb681530cfc053871719560bec0618773185e534c65880a1198230dc65781551ece1c3c398813f0a163e5466280a9198e04ce3088c5281530bec0508cc101d654c2050c49d093e330c663861121bd004666380a11985)) (q (ReplayFast.packedGroup 6 0x45c618b9170a2170f6c8855283a1a24a7c224513184ca44c2163c3b1058d0a6e14f9257053549c6308829ca4b30a7c14d804924af038c0365255a72e4ab291dc8fd250548461e486ef0a3648ec3714f539ea648442a85251a07a05d419290bc8f2f16343cb4d7783d235da927c3d5200d23f6089810f11f948c69cb8366a0f7157c8e75077a0ee43a2786c34f282138d604b90d11aca4d2478681b48ecb1a843b24e318762025c9a481b508ce41ea3b2c3cb0ec90b1e04b82c689e300942784db99c6a38c429e8db8a43f042c00650a7874a429a906c325062e048a492c1ed124943a62c690e88f2f146c332839f251a05cc0b88796a1ff43fc29a4ed99db216ca213c2ab0ada025c906841d084e1252906c3a514ce00ac1c893aea40b046c9b8520381ee05228f6d379029147462b38d92a397093c9ba51c5849e0b228bdc5651b253c7637a83ab1e390cee8bd833a876b047c1da867528a146666398c8f0b5a32325c2c15502a22e12855c55d215545ae1d2916aa3031c0438793f6a2ff52dc29c517b8cea14222c4c58921fd45c612083b4a2df0c3c95151618dd640a2224c3b10891454e08f83af28a219d419c514f84024d42752c0531d49451e2718e46998b0e7c1e492e5198944e62b6849699cb33940be817b1a3d3396002817919c9407e80f9046a25f01ec90f511b8d7e1b1c208511987460b2266cd165088d12c6038807719b111d62a584b108e9443e1d183949f7b1a1c7de4f4b8936131c7a58086a21b390c2845065a0ca4dda885c6ed27b53fc63388ff0a1e3039c1fb830aa1c7472c4db85eea17f189c94d50a9996a4edc82650978b72133284ac0671a4600c40024f0182a63c0223bc4b308ed424e03e91ec9cf301cc73c5091815e02f426a507fa5a22da2572c5730ae22b927fbc67d1fed41e61e4839f072941c60229468a0a31b8c66686e4a09b00c4066815700c5410603a82cd0e5140e607584d49b9f373c5c050158dde0f240514e9f9d3e33b2809c66f0ce61852806c3db27b536b66d68842a0031f1c4214fff8d3e106461c84549dab0fa47aa879f0cba451a4cdc99b122925c63f5879f03e225c476a4ffb8baa17ba4b8d30f0b61174e2e985ee91cb23944b889b9021a2932525c23122c9263e0a18108928b0914591493b80aa179c77f4901846e090c01547178e2e24ec0898900890306143a9874f1d763b14240490987ce1e7c3d08785101641fa471c8e3131e043c0868a4a91c72514471811312113fc608486d49adf348463c8d6e9fdf1aa429c4fe18c4e486a16bc2db05ae37927efc2151dce184a7edc16916d93f5e0b48ac3139607a44af4fc196724a4c4e94c398b3630e20a7c101029d3ef6344868315152c4e2608b1290ff06ec43f4f4981d23d223c0c3210f01184e16d86129f3719f4a624f9580ea51622dfc1d50b7d3e0e1d592309efb53049714f3788c653ca262c66709893b7e0758ef6900315944004d71896a35c21a4c3ad06913afe07590009d6b07447894ead8ad242522c5c55b0b15375e1b994669b7b0314a1a4d23805e513265ac17927fd29560118a54947f159451f4cb18dda32d25cfc55d20f12bae0cf8b9e95cf189c8094adf81be51da1c4c3891fdd0f5e1eb93d294d30ebc9b94a67874a4e92532c32126f50fce10183f294b71a3475a4a55802e3fc2528c55f270d29261cf8ebe947f1bd48854a3988324e7a519cadf15d615d4573473b8e764e3a249ce812376124a4bbc9770541263606d9054920f014476f487f818e528a1b0c1c3287d0d76013802906ba051c0a580bb089e09ba1aec35d06c2408a401c1d921e10fe61f683f90d951316335867315dd0eee08e81170da905a60b481eb03e226820b4d271123904b60968a6725d2241c0968a670776296c0b48a3303e21ac440887e51e6d04b60968a5f13c228e437583bb14b6130409f8a650c72186c35c86eb14d218b4262865905ee189c122921d1c7a3e9415144c58776296c0b48a3310061f942d981f1120d04b651f8a5f2332297c4f0898d0776296c0b48a3303da28e426085b30fd61f14483887f14a214ac524810f297642fc52a815f0abe1314096487f8776142c299843924391fb614585f082d30eec52d816914a21fb4534857510fe299c9748e4b145b191c756487f947e241c0b48a510fda29a4346887f14aa32c41ba8a2d23ea3ad42b685690f9e263452487c5297532c665890eb0c42297a658c16914a20eec52d87ed14d215d46eb8a650c724fc243fc55f23e91fb651f8cb114ce19e40b48a510776296c43f87ed0ada157c2b4898d14aa29242b892a106ea28b46de8906996332c46914f538cea19b428d854d1d41348e0b48a510d0e0eec52d8a550ae2493a658ca3f0abe297c33d87ec8ecb0dcc65846d1826e1d920b4cea914ce4ba47548a67147e1b444c681691ea629544f083bb14b61bbc1d580972052348c5244f538da24bcc4c6416993c23aa45338dd70da226341d58a3f14d23d4c52a84e926fe4d4c239856d0aa6410443f809727c248340b44f538d060eec52d8573249d3d161d5830904021042754c6d1131a28fc411c56d0756430a368ca3f0776296c36887eb1e891b464118a490da229a43e28a5f0cf62784749855f14aa52ec48348238da229a433e8a3f0ad21fb674989e08da31b4453387ed1ea51b467c189071ea6) (ReplayFast.packedGroup 6 0xc8ca0045fb8bf649ec90b8ac28bf7267446e81f1138d0c8e1918a190c4651da1dfd22112fd0c8e35485370cfa158c1d18fb1064619f42b183a3045e180c1df823126f61aa435888090f0a0e0409685fb23ee244408689988c0701f400f80b5016e20b47f943bfa6f608bc354867d0ac61ac440387cd064604fc1c0812d0bf6180c59184e30ac60e8c33e89bd20e616ec8e181710b161ddc060806d077d180e4df810d12c917ee8b48a6d122226640f48d190b9a41ca191c3a30646005c906939c864708bc390813f1da20c8c74e890101f23a5c15a872f16450c8e2b1867d287e04fc3548af10a0208bc768867d07024dec1918603157a296c2fd4abda6f61ac4404878502160c341968a5e8e5f158c33e872e8bf7140433e86770bf62af2301c13f045e3b44337860314b62af611786a90ac60e8c09f867d07020efc14c890b23060acc24b8b2292170e8c485472fa1ee41ca191c7211c361cbc3378673064641c4648845f1cb63892397c72f14b701140368123015e03e4a55472f8c1e0a7a213d4c115790efe13482fd053108bea7482410cfe1aa48568317001a4c7c117811f0f260b1c08a8427237a14d2117d4e9075a08bc98f867f0d521cbc1df49bd811e48221dfd4e9048208bc98f800d26e61d1409f86a9137a0efc2b2855f16ca2cd45bc8d8d16ad0efe18b90ad075a19fc1fa86f7077e296c7dec01d012a014c93a4a5b8d46049401380f9217602f488a91831cde123a1dfc3bf012a014c8c18496937b0034085937b1f7a1ab440487c512ca26f484e8b34877f049401380f928a64dc4a4d422fa9d24c7c120800d062e42b41d6813f0cfe43d409092bf22621b5433b822f0d021a749cf937b075a3fdc356856926e60c5c35486f729322de45a583bf16ad26fe4ec88e1133226fc52d89c4a1df07a4877490b92164b02a50c6752942504a397c72f0a7153ae7d082c8a63f4c7ca74d4bf1431539e085815f03014d961d79364a9cb25a4565876b13a54ca618a86a506e209ac1b4867f02864ca499554e3a6f60edc4bf876b11e9538612380530679537e9cf932b0679537618c939f0eee4dba6cec1371b3a3b02a6dc6f727d538c61e492d0845f099411743b5885638c2129c30313f508fe08f83b528a2094c11f54d98b1a32c4376925b0c6e4422a6bc137068953560a6941103a2102aa69c6ef29a33fdc59152a58d5e3d5440482f70ea24a94164422f855608ba898d1311c85531609f89fa937b26c477489bca97707ac2d9506fa00e41bc40b54ab874642ea898c2ab22614c7e09f8b228db3076436c50a98a7a42a28e5c3ad239542768258b4a8d0f1a14343502182e64c7a544c11b048e08e4544411b875e408419e811b26dd2a261d7920526de0ce2534c0510055299e53485eb0ce64272343c6870d122a221fdc3b102d6299c0da8e970362022c2e683fb224643f29bdc61f0c324dec57a54a3822636ba11fc23f1c8552862c6838f239949460ed9250a78317549e054778baa4f044fd5469a5062c8a95fc67d257d2d6e5ad857116994dee9bd813f0c3e27daa33c67b0e5d516602793b4a89b401c2c78a3f279d3c663448f18a89708141104f19861e3c62a22c563287f1bb483953f98cf617949fc5429876241d2a00c6a90a69403e059830a88b7116c80786e0a77f4d6c09253bd809a01440db53638baa10648f7517d83be0db21a6c2a3069a0a7281fc58f0ba12b5e2cb903e946f4d8c30f8619146e4dec30b8ad726f6187c30c917d15e92b5e21c8437277e2b5a8bec61722f94d8e30f861926f64d8c57a4a37946e186430f8af4946f4dec30b85d5146e50049de4eb38ace1bd47594a37a6f64d8ca14861f0c324dec51b837104923a12808c249202150a6a14861926f64d8c95c8b3aa8534dec9b1861912d54d8e33d85d5089e4d8ca145435849608ec01554299d9a185c91492cf049600aa7e5c5d70bb24e7a1f5c3eb1f954e9e9d393f0a62f03dc07c9316a74f185c9dd867b1d9a17a4338866b274d4ffe20c93fe92bb267c0f481ed12b9500620c85e8a7ff17a47f485eaa7f313fc33b53f19d9a185c2f885eb27cb10fc84053e3886a17a29efcecd0c2e42362f8843521194f5e35083dd0b261b929e9c55b0d9541fe83f8b5283c705140f152e1815e4b821e9c0450a110f461e883d301814e7e090939ea7a310642a753b78b4e076c2ab52319b0a0554646439d863a4784918839ca75f185425a93dea74f241c284530780aa4c1a9d2cda5097247728a8c14322a14e7e08c802aa49b240c9264cc38d4a0b941738cc2a7371bb42c69288a7334e5c1b6516b87aa45aa9c3d08324ed4dfe04a8496827b0b4409e51978ca2194c8cb537b8c3e2bc29bcc0f706d14dde2b4848e902b29949c646458ca2191440a44eb89d646f265ec20719794dd607c8124888b02442225373862e0de48624e358ada38d29b8c1e121752b8651985730afa2b829b4c3b126cf025c2b681b2a6a70c0c9a8c6f5040a028a718c56d1c614cd60198fdca62f0e741b6530fa4a60db297ec1e916e54bd68118e88a5d30f241cf86a11b4a47749e890d28fab40a411045458faa1512968d44b0dc54b3634e8cc4a57f13848de52b185fa0c1406052af8a5e0832956c1d102994a8605980bd04114a7e2cd80c0a51b21ac9e74cb38d3e166c6595285a3ee3b3c118810b2505))) (q (q (ReplayFast.packedGroup 6 0x163492d4767887242aa385d43524511b5e7ff83388cbf138c9c291c28c3b10d4528458f83d627ba27dc5d51f3513668a994c1086e046a1fec9031a310fce46a899a87d3047408b9080875f19b48e6433b9aca4e449af4323a6f61aa419d8a6d12221ac440488130ea21e94191899903d21dac1f483b313da0bdc1d183af048a0b2404083bf07020034a7391d4877f04fc1228a9c86470cec9bd86b110121f141918a9913da08fc541824904990c8e19d89ed06460cec4888a9914da04b49bd86b110261e9412283bf152a14a495c8a82877f07c41f482f70c390ebe54c833b86464dec34486ab10121e1427d833b075e0efc096822f07fa0fcc40b906f0b1e1bb425692a10ba215944fd43f38cbe4dec3448a0307e6136447a870b12fd197e270852907e50ff6a718a2287e719fc9bd86890d56204c3d288110fca3f5c63083e7076625fc50b8a231dba0c5c8ed856f24fe3ae482f43af867613ec19183a3075e08bc12083f30dae1d9c9bd86890d56201c72483a310261e94006810b0efa0ff48ba89d90cbe25ba3bec3a320de401ca3380b30766026c1f282f723891d9e34483a3001a042c3b381e5254231848378d9c8ecf4dec34486ab100e392447e881720de163c37684ad0ba2159459146d79fae4dec34486ab10261e9400683e907ce0bdc1d982c923aa012c9ba43f3864614a41f943fd93aa25ac8778b7e87e70ebc12083a3067613ec3448fd707e61b441a490b5086e10fc4d68b0b0ef90fce27d833b075e3f5c106822f26f61a2435588130f4a1aa41f383b323aa476c8708e410c52370a1d7c32307460cec27d937b0d121aac40987a510121e143548381025a47dc76782311e8214a47eb83e905ee0ebc09f8a9c875f4dec34486ab10121e1484e433b89f64dec34486ab100e392440487c506460cec1d7822f15a22864124822107e61d9c0068ccb0216210c5b0917516b90ebe19d937b0d121aac4048785064604b45688ee4867713ec9bd86890d56201c72488090f8a1aa436b833b045e09044d083af0ece09361fe824d001a3f244ce49a18676090411786d7064613ec9bd86890d56201c7248fef07e623f65b8917516f11d9e5508b3a86771b5c1d184fb26f61a2435588130f4a20243c286a9070204b48fb8231067619ec09f8a9d05ee4cf429c94b7167e4c844b7433ba6f61a2435588090f0a13ec09688130f4a0cea36bd1710ad60c8c1d184fb26f61a2435588130f4a20243c286a9025a4a14767810b0a521b5c5919029162a1bda27dc9f3123a4dec34486ab10121e1447e89a11d8604b43e283230d520e8c1208ac714ce2abc79f810f157613ec21590af1cca17bc149867305921d9c025812501f235a429c4a6784821b4455648fd93e63c641208ac711fa2ab45338e849e330c8c48e937b0d121aac4048785025a2b1c7678f19155a042c8528aae9dcb23d49908a029b3b4a944ec43f38ace401c40b83f320dd2c5634f8b1487e712b47d883f31d090ebe11f83af0cf645fa58ac4e10a2242e421f843725d52c2e08592a495a314a41104acd8b3a4a7a550d175167d299e1498448930b390414c48fda16a299a444c8fd24762612191c32328011a1e171826e8cbf07a4952461d889229da19dd1f71d9e08c4085946886470c8c19d8a9913da2224288843914ed144612283ad8ad617bc9f392ef0bae047493b4323875a0cec1918511025a45a4085856b14324e8422b4511943208fe124823e875b0eb419d8af1207e2b621d6c323075a1a1c9bd86ab100e1f343c686a9123a4d2c5598acd1b3a144428983b30cbe15bc30e862b0d9e2b4437386ed0a6d2a7616082c91c8250521d6c33b06461a1c9bd86ab10261e94404878522e204b48fb8ecf0462042c9418b0d075a04dc49b43ad8ad6201c3e688090f0a14449a18ee486770cec1d683230d0e4dec35588090f0a0efc09646d1a13252e436843ad86760eb4124886b13f64264368cfcb1ed90eb619d8a18855b24cc58582ad16290cee354853706761b4412283230d0e4dec355880f0fc604b41d68999153a24449ec8ef9154219848bb43ada2d2042c7b68937158626b219dc6d10d520cec29b4349875a43d44ce85ef0ce60d2219dc2450ac60cec61bc437087e141c61b433b875a43d44ce812106751b46191868726f61aac40487850da22a6484ec9cf12ca3b0c09646d1953209049bd89cf12ca2b1c5a581e9243e1b4281fc56b23c530c661c8c309fff19d4a6e4ff390ea53627d8c6ed207d330e1718cc29e4f0ea48a74abd9ffe4d0a4dfc02115790e1624e8384884f03544df423f884e08fa756c66f294108fea60823e9d2f15848534e5985ca43c261cc69f187116fe07485be9b1b1bb49eb4c838bae4f8a258c0730961053e1ad814e89cb1394756454183461414093437586ea150217fc0ad05fd1c0e02d870298874f1ca07438987260e223dbc0cf0f6d0f5e05d83d68fbf071c3ef4c37a16a30da561c6891e4d2af600d8c8294b7034ca7f400f8382003a1c2c1c10709098616d82608ef7034c3bd4009838e002247dc46311f5292ea5e9496937f0704a2d401580ee00524ced0b518852376a4f949a8c074b9497b411b9cb2046a191c3231532188c09f9476864708bc096937b0d62204c3d283230c0645a47228b231432042c1189283158d1cbe31193c08c07188c5258e448647) (ReplayFast.packedGroup 6 0x2864124831906e23a121cad27500960b8404c848f0166497a1bec69f0a690d267728396848307c4120433d9b42244218cc00706450936477884311d906160f48184848307a44bd423f81760abc1ca411583e23b62006c0070646182c1be8b81000e0c8c305837d063226846e7890b04921e4c856800d022a420411f8317074219fc2f7833d0482464490291c5083e0654340839707661b4c40f87c5049a2cf219ec0070c160df419e4319800e0c8c305837d170226744858249001a0c5c1d080070646182c1be89a10632014c1a48439164d0906155824086930c8c9ba839707660d2467688250f4a2a7c4b690ef13ad0d261918b7c8633001c191860b06fa242c12483190692288218cc3191cca242a18cc90b049200343058aed0742001c1be89a1062e0a4c19e91c500964dd418c49a1a97e242a4cec0070c160c8c1be8ace9217001c305837d073509061208317000e242c17e8fac87370c8c5bb4395872a07641cd4985817e09ba492c50714cd1a8e3518534923703ac81293130615244e1db8b7a920f341c63c8c4e90d732546e881571a9d1dc65cf89588daf31644994687a4fa1252305ce8504920c5c8628a188bb702fc93944eba4722cfa26cc323164d0e9ea4a82c086f7411c4c2437985461a1c14f436f963e2b6a1b4c55b251d0cf61918a208673187c4b34337924a244a199c0bf201d0c6e07182c8863342ec05e845485bb0b746394239817602bc185422f92ba246a10ed38b0aa504866488dcd02aa362208cd07f16862d6a003c119000e0e9c1bc8cbd11ee01b4022833c82330de408c8e850482088208cc99d000e19fc84d8e990492427c3378673063241c402293bf086e17ba003c3a70cfe046400385670dea1b2a003c12113421a9c08c837921b619fc00394050a721bcc8aa836f05120dec0d19192824304648e8909b043a04641bc83a715120904181802926ca048210eca1915ce04641bc8a1909b214e2090cd0b0a710466090874502425024090940513421a9c1bc8315023208741178369074e1bd400384110cfe09dc2948c810b9627bc4fa422f874e268418a85291541087609081190dea0de44d083a70cfe43043538315280a0e9c550827106d104860908241024204641bc83a710d6087411c833906360c6437a8379134214b41d382492656113c1174239823208744358121074e0de437a89a10a5a092411c8333045f18a46e1421d843a0de49c9421d824204641248d93043a45ec220421d86f221ac090822f05120c0412483c7043908be1448301074e04641bc824900a21bd44d0840b03fe14a40928027088e08765788f9d13dd048608c8379134208741818120843b426c1d3833d0dea0ccc117412186f204646c983a7067a4064339866f0cfe3ae42f78a188233046457383790232048450c83a724da090491589bd0439046608c874502320e9c8088a18866719fc1238051066608e427585f90c160a82123c2a30c0a0a62117c3a715a1046629c8121134213841bc83a70cfe426c36b851f231204641178247120e0ccc811424786f20e9c80c86d1063218a478c83011db908be227833682430de44d083a70242501418a86a7045e14ac8aa8aa1266d08be090831513421a9c33f90230ee2001ca028239045e3a0c08c8538845f50144d09329045e2332090c1210bb626841bc8699218e14ac50e8289048e0dec7478455004e04949c945db86f23a12090c5390242426c1d383790bb608e41238b3b0832092414484cd1b61176e2ed81210602426c1bc83a720323b743398fff0bde18a276ed019053e0c6413745dba1360de44d083a7089e14e419bc5db1f360c6c18c94de824314e41bc939306f20cdc18c8333053204846698edd04dd048619b812121364dbc22789a0866f0464090909b06f226841d383371d324afc11c86291e313ffea70937c9b1f460c2664d6f8bf2533a64fc53d193d341e6b7815702aa341a62ecd8f18b913ae76384eb00553f2e01384469f93266c6c54f3f8ad615b42204c7998f231726c7cd9508be363a78cc2a11b8625dc66986f51db93b969cb836293ab130449849a1934227546c9c5631b25275629b89d513413b76570840696774dbc59d4db193de2bc2589c5631b612c2658984c11611342e3798a1d1a150dee1d3837b0de6104275cc053277d3806029844695a3406418c8d0a85bb2b446e442d585aa0b7416d8e009343268429a4eb195ce2862576c027003a0492572c60119592b8605880bb04150ac615891a294672b845198ae515d939c6018802f0009370e1508cd30811367606681f89a17342c2044ccb896a415a644c27323dd27be4f78ccb08c611746444ccb9922117c70d4cbd8dea32f236bc50708661b5a61bc2151dce51ea5bfc5052185176e33985db0bba2cee9cf8338962b43746299298961718848754ad188be371a550c337067201447384a9d85ce18f2533c0531cde009c09249d586f61bcc1d389d494a33a3c92349ef9c4a32342308e1693ab53444ea8ff713f5275661b913693432b9c4ced3731431266e8e48afa92df42049b58e9092d752e421c9242809b3db4a5c84390ad24e8493a804d221a524c04c80b301be11ec758465f89c6197c20d855692232b5c8e7847302da00aa47ec2f10dc52356930864926791df67b684392926094488643b59086469408583b48ed7)) (q (ReplayFast.packedGroup 6 0x3ffe21c85f09fe33db411f4fbfa66a2f1240ac66d102935f63608d7c986b0dd429a8c351f7d3f169a189ee9f7f0dd429b4e4f946e393a7ddc8e50c5a237a715c59f0c72266c5198e2a87a701b48d783d29f5b188435e426d855609b27c1c6f7205133969a4831d222526864d0929899b733946cf8ce519b6343a4d2d3b100560944846491192222692769c6712446390a421c5731da6210a516ca2d210d3df60e78e509ea335944de86869ba31a9c6e84f198cf23c627a5cc431ac93c663758e56931f0c844c74eeda1ba506422b84230aa11f4e3e9923c9dcb1bc485f4edd8aea16ba765c27d19013af626293430bd116be2d790c924790fa69f283e89d6317841f44a658d36188491f91650baa19e41358a65083250d2752c5e90bd601548324e998d3614ac18f8da104aa502c9624e6b886a10f49b54e658c5a2de21d0c6a5074128261d18a0883173af40c54d7993ae044c59e44f59af23d32233cd6526be10ac23384f48d0f1a1c2664a398e4228e271ac69b04d618941b1935d044a18542908f6f02910ba695386a705d1359e135800d1ace30f4a10829e9ba30c849e14375863a0f0c1cf83749b871c842724db18ad6047475294509b270c0c50d421da72e08724bdc26b1b264e5c4bd8da18d3619e440ac6710cea20520efd39703be345a6c9c26b2555359e19080f71a19125618e83a31af60f5496844939d02124c24a4c818d42320268bc55d1a2d17d636085f49a9f08ac1d34d1789c60872686c26b25510e861d092a89a170c2c735931a931f13b44c74d078556515a66bca39120127d66c686a113e932f600b8023088e4f2264ac2371dae423c4804c8187aa478263cc3c323c10c7e012831f04c64e32035cf7300d531c6024844698b74d1c87e4c518ada024c9134c43812e0ec42b690d1188606ca623ce8129992dee7a88d2295b7324456d8cf2923f2dec036407f80fe247a621c0f927512dee0728ef096b74ef412a497f92fe2d0c5014b29804e05d2592c0511f7e048a52cc26b0bbd271e4e38a588d13274c54d8689061e3be44b449c792b6271c7618a92963b0d1c5914b0d86062862556c37304d63e4c9ac94f694ab0c241808d990181292e5228ecf14fd17b61d88e348bbb006c2f6426d8bba09b21fdc02507f526b60068fba85ff15a417f495d864a4c5a3f1c3e112b91ea697492948bdb00842f6471782ee1c5a2e9c1bb0f510d568b583548853259495c8b34875b0eac89d4347a98a08fe214823f068e1f8c2e989fb135a0ec47be9029075a10fc21b83b10a7e0aac62147e38ba60d1c11f8429135a15ac3f18220935b1aa429c85d38ba60d1c2b386ed285227ea407c6ed0dc2410c88045d388520d1c2e9823f0ace27ec3f1c67b063a295483983ad087e10dc62185d905564ee23c0c31d27320e5a32fc0cb1e95174e0068780868f174c4fd834716b619eca2245d3847e00344fd812d164a0e8c3428fd7126e2ab44d6810d25490d1e1a3823f16b619ec59489fb0d521bdc2e9855d20e5174e58e8ad91e8e2c5a1a3cb2916b614a49bd86b1100e1f3440787e3164a27ec52591770ba6138c1d18563087e10dc1a383a7072223720b9c55d02e6197a525cb25162e4d84586470987460f54525870896b700349bd8b03025a2d0c4d6498da4a60e5a1f4c67107d251423c0cb03025a4ae449b43498d4e0d22129c43f086e25ba11fc253047d0ba618e839f0786434c1748348868f52a4a0b855284db0c7c136423f847e0d1c62389fa868f08fc21489fb07520b241e18373081e101c4c68aeb27cd08fe214823f075627ec16483730786101c0c79294847f08fc35483470a6116269ac94f706c50d1e11f8429073e0f0c94a906905920dcc20380db0a4d08fe214823f06e63c7211fc347085219ec2f885ef0ce619ac2ec823e86a3156c2c4423f8dea0e7c1e18781047e299c544828108110d1e214800d0cf63a9c5ad8f1d26a20d1c1a893a928b240725adc6f508522d6c4fd423f863a0e7ca169295047e51520efc1df23852d6e1b983a9059226342084aed87620c0c1df442994ee2bb45ad89fb064610a45bd4c47a05252c41d68437087e310c1558f38988749142b5802b0a0e0fea5bdc68926f619ec5bd86ad100e392409f8b1d162e2c9496f8b2896f73a4c181922b034e4052214c9fb15da0c8c2b08f83076205bc21485ef1d4a197c221841d18852d6e5768b5b0645242e659890a96b719ec7594b438226196c92586aa9677165c9854aeda6f6003435888090f0a2bb258fceed27e52bb609689ad14ee3b0c49b4ae789822c8256dd4831ff92b4636482c8954308548d44a89a61e44aa533c6f527a51cee0e5873a8117022c92e44f189e2089a4fac5b9265e0f6c8e649d5815e4b724d4c2232059242e5669446879b1bbc1e693da8ecf19cc7f8404d8ece01323a2c56327411b464218a02874303dc9c6400d801a0c5c6288eb086334cbc73a400d87420034808874513510036006831916ed0926765904a801b00341d0890b0492519c29c424984921b420f1c0c1159a0f740f149a98632286a4d0d20f0c792676056806c92f7154c0ef821c923f12cc3704911898226a2485cb2306322b9c59348fd99ae343400248efa286316a3c9c26f19a623f220fcfc5083e177a18cc00706321d14191460b988e345c63881531acd0dc64ea891e8633) (q (ReplayFast.packedGroup 6 0xe140438df10186131a001c0570f7e1eec389800f00060192000c0871be237cc24e8385018601c40008d7300b2072c6744001810e37c46f9849d070a00046df80e118fa00bc7dc4897880237d2000c071010e37c46f9849d070a225c2858cab001e0004740865f1bdd32ae1c280871be2030c65548979be6070403880871be212741c280c3112e33a63d88cab8f76131a44bc3850a42225a4acc0591ae50e160438df1070a37d42318c7d01c6195c6f34385810e37c40598d6f12b217f428585210a3232ac85b8d731be6038c06c80e119d201646f38ce71b7e390c38c87dd001e0e1416686cd1f4637926b7c0871be2030c0598bf11bee39546f98e711bda168c20c90571ade142c2908d7300b2072c74c8ee31bce03740738ce71b7e34f42d68f031a56014c7764f0382fe3c249aa4eed815a4912771c0871be2193c6fb4e99810e37c424f80c301c603646f38ce705a601c478b8e429ce3021c6f8845f18fa038c3278de69cab021c6f8849f018602cc05791eb28d614646f68def08a6117c03b8027003a31f473980e301b23e3c6df8de719ce35cc72182d300b206f478b4e4381920a3c6ec4e3582ee05ec6d180f9233d16a61c88da2810f039463e80df19ce16a40438ffc8b53039407480b3015e16a469e4dc78a42480a043c7110e36039463e80df19ce00bc06180869a2b0e446f24d13a31e34aa655cc7d1be2117c2d18dec927b36fc63e8d3d02ae3c1469548d9927a07b446c4bbb97761b2a51ac3b30ade206a516c6790dd644724d1c67b1ca925ee31c8e2c924300345224889848a0d1a40dca3710351f8e3bd820e8d47320ca1a908c8b7f1a5c35144ef911224844d1810d146904269508cab225e3e9c084447b874619ec12284ef0be211ec21e921b0ce63ffc9d8816d027e1b2c7bd89bd090e01b42df90bf0a7116fe0068f2b0b7e049c10688df12f608be3f1822e92f7344c68f8d15188a348423182328b7f049c1068f431fae34846898d1f1a2a311430d823288f70ea4181847a89df189c1d18f7b1fee14e223dc6cb091a0b220b6d1e709de05b486883b126ce03e403d867b08f6094421a93490726444a23dc16d21a20ec49b380f900f616fc981908108f516fe1d8816d02de4d9a277d1e7076205b49b3807b21a203e43359225048a11ee2f78435055600aa19dc4c11dc505b60b6867b0762173472a416da4c615b46c8912309de05b478c833b08f625ec29c433b812e15b40148027003a10d419d92f10d0d05b6931867b02da1bdc88e416da4c6448c2778627190605b2277d35f01d228b20b6c56d1b2213bc931912302da11ea277c627134905b69319123012e15b41d8867b02da13bc9a781b526ae16fc0ea80fb0d32359472886770bca1122516c4d526bd062e0868ec303d6062a322c5750c8a28b26e0c00d0259368620a8c55256602126c5c507275135b627f84469a8f00345314ce58036510266bc53b0b3d322607987df8a7a1f7a1f7c6f50d920fbc2e84aed8c5226cc6a4434987860e7c18e834918f112060f58573090115262a4859e86f704fc79c921906060914576837a99030eac33d86ef1ca931de34b8fac953b083468c45b78baa188434b8c8885db0f241cf86e30a364b4454e80b105da103416290310b6d31a6088897115ef1e143e2832d0cc64af24ceccb11b1a442c06046ad802e2672342c6ad1e7a1a1457b425184a208f40154b099ce2018a560c2cf22f1267e0db81b301f250823f1c99f0fc607ac5604ae78776514256acc8b191e14f46344ab5843e003412a4a339d0251249a1848e92f7025c78184e30efa524c9c349598bfa314a493c49b0ff124963d391b88feb00d40329473019a37023bdc1d303aa499a320d12326da48bc32046d7a046116a2f6c1b71efa06d21aec0191f950d66891924686ab0b9476443219a3e31dc0a98d6c85bb116422b80b306d5099e31489b31b99077e51c84568233077c08c8c8084c71c84091936b26f1077e08c85370a661a6c0ef89051c6a1894360897b04c60e84339901323de11347c04263920a1b0c36086251b42142492c8e9919ae009c1908d0125524e5c57982a126823e847d280b325f5077e08c85371b421314961411984d614dc50c8b150a6e1a6c13186bd0d86339413582630a66099c2668c350232077c768850113de0d5471541df8a6e14cc34d86bd0d861b0492a8a3309c60d5208cc533099a30d416e892513de249c08c81df041a04842fd8ad4823308342cf85fb02310b7610682dd03be1b5a16ec4cd1f8a351a131c533186a09ac13382830bda2b9c131811d1c860d541318c3504d614dc133828304fa09dc2f68ae7022e04740158177099a1a6c33c859f12b22c2476886391c560b743fa902306ba0d646c08d8b229a0f8c3bd86cf15692c261d88aeb05912b9e29983b10ad649547768a33899a167c4ac8643219e28cc5848ae68bdb0a0c13585ed0e42115a2f6c533041a14dc33c941921ba115c1ae8b9f18b22562133c26704c630d42f68dc699cb09ec13a94ea8bdb14cc29b869b0cf217b408e81171da2339401545ed8a6617b4272843b25d5371e2998dc304d6115a6a3c20d0b3e04645198c8f1a8e055c4934ad59b8e2b546e44dcb8d861b0405081b5039e507a08cc1191b95403e256929892b3167c266837112b2388a2c4c6a1079616246d2423f847e) (ReplayFast.packedGroup 6 0x3746f380d918fa053c6f9821f1b7e07040438df1093a0e1406180890eba1d7c3898f950cae37946fa81390fea510c0328ded1bb200b42f382b5156904e6000800319ce036410f80af03ed02260018ce702c603746f380d9029e37cc10f8dbf0382021c6f885ad0002030c057842703ea0f8c6f5835b1279000e0a78df3043e36fc0438df10b5a12741c280c3098e1ef438d8089027a34ac10f8dbf000602bc0bb817b027104f60438df1029e37cc10f8dbf0b5a12741c280c3006e05fc9938084825737ac1c68de4800714ec001813d1b46051c673817b02fa36fc69580e101ce04ac02882988257000429d8003027a368c0a38ce702fa34ac07d814f238604aa0a3c14f000214ec09e91c31b46000c0bb80db1b7e05e469580fb062e451209ec0871be2053c6f9849d000202bc1c78deb07260c740e68de5027a339c06c80dd01b631f46f38dbf1f2a16b41f1875f127a367209ec001000605dc1c98de500ea0e3c6f582d7029e37cc0e6813d18fa03842e98dbe827b021c6f8814f1be612741c2802f2a5d000e0438df1029e37cc00083850186000c6738071028e36fc07080e718fa379c02b802f037e07e46b9825f287a368c10880851bd604f438c425f8f761d1a108c38f000107e6080852123f506fe0a78df30002071c0e581cd1b4635cc6f5835b21c1051e0018ce7010e37c40a78df3093a00041c280c3015e16b40e081bf1bd6051c6b981f91bda08442c087e10e6a4d5423a4211816620620fcd32723fd06fe0a78df30382021c6f885ad03ca000406180af037e07d421383e31bce038c0fbcd3d02023e3a0dfc14f1be607040438df10b5a12743ac87dd0b061b34367903b1bed000e0438df1029e37cc24e8001018602bc06c80dd01b631f46f38dbf00ae16b40e08163028e37ac1f182d1084e1d643ee8e790b02000c6d1414782020d6c0a34163810e37c40a78df301b636fc2d680d9018635cc69e8cbb0eba1c4c23b414f80020e140438df10186146410f8dbf037e47ac6f681f718fa15343fa80350e1e1c4438a87430e361d7c2a58da3029e47fc0f981f519ce16ac06e89d51bce14ec1f181631bd603d42d4414fa3d637b41c28087043e07dc2a68c7d0fea1c543af80010a3236fc0df8df10186084467380dd1bce053c4ea85ab0c9e07e46fb83e304be37aa0a7c21119ce087c6df854b1b4605e4695804b000203ec8f58ded03ee15341c2808718fa1fd438787a7029e37c4056853b237237bc210936f0245152e8f58ded070a021c10f81f70a9a31f43fa870f0f4e053c0008df1015e04140ba91fd0a9508468f58ded070a021c10f81f70a9a31f43fa870f0f4e053c6df80011be202bc0bd82111b4637bc08281750a7646e20fbc14f043e36fc00080d919ce07dc2e9c17f1a560114906414fa3d6087c6df8385010e37c40a780e31bce3bc43278df7197237ac20383e31545053e2e98da302ee47ac6f680010a32087c6df81bf070a021c6f880c318fa15343fa8035200a1c3c38a81f319ce1d0c3af80dd03ea379c2d583e313aa37ac29d814f02c603d46b945d382ee47ac6f680010a32087c6df81bf0ce619bc33a8385010e37c40618bf10ba631f42a680570fea40143898ce701ba02346f39491222237946f7849b2081174e0bb81f7a3d637b40008519043e36fc0df86730cde021c6f880c3015e2fc407180d91bce339c01d91ff0e3e1d7c3278df7197237ac1f182d103ee12fc8f68959101906fe0df81bd1bd616a60a78d72842305fc108454d843e146400086730cde02bc5f891ed1a79087e05780b10166416c67380e1043e31f22a5c53b237237ba23bcc7d070a3da2095c177001a04aa23acd2b001a03ec6c542119c6a34aa09ccc2f1b45000600080b317e216a409c8ce701b20374150413997e202cc00085a91bea47ac28c80871be211dc6f380e701c636fc63e84750c9637dc09c92ed0db639a209ccded010e37c40408df500020e1406180af17e240bc30682111bde124424d84c70b564b844ea8eab0dbe14ec2a6937b06ca368c587943114f2174c09c8d7288eb36fc3df87bd0e261c6c3038d128423152c23a821113a911de00080871be22fc405984770b53146457290dc8003021c6f880b317e237cc00085ad1b7e039c6f385a90e462b9422c47238a3e145c97a45a9810e37c423bc6571be9087e1c2800f96f61fba001c50b272d00060438df11be6127400085a91bde108410f8ce701b2037463e8de705a6003c6fb87bf08ee1c4c2418002843f37cc0438df1093a087c39187c1001d087e6f980010b5237bc21080ad195631f407180e11bce36fc16982cd1bee379423b8e9b0192463c2af8dd91a56514c10f8a689957021c6f8849d070a003c3df87bb8e26348a303c05d070a02bc3038dbc8b53021c6f8849d070a02bc00787bf0f7a1c4c3d9871b0b52379c06e80e701c6339c6df8c7d231e36f469586079b8e34f22d4c385010e37c45f882d105a60b346f58df71bca1eec67380c91bb2087c2d48ded00aa348c63e80e10c0e344c6df45a9a37214f42d44607816602b420c802b08aa3a34303935a8f7737940438df101b231f43dd8df51e6e376415a8ea28f7737dc0438df10802000e39b8dec8003021c6f88df3093a000467380d901b6003c63e80571b7e021c6f8849d070a030c3dd80031cf234f48948da2801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39bc08d8d8a83e7002c0d5cbf1230505860b08dbf035631f401780c5001605dc2d580091fc621fa0b0c1ab02ee06346d181611ae614849f4416182c231f401780c50e3202120b0c74302c106ae0a38ded034700048d741478346032c06281471be1068e0058001034635cc9ee803b02ee16ac0048c7d200a37c42e58dbf1fc632ea0d1c03b001605dc2d58009000203dc7ae8df327ba31f48028df10b9636fc0e08fe4828f532463e406b81aa00240354087a0a60d82005c147001200040d18ded27ba31f40438dbf0a66142c0058df128e61c3c39885211ae60d846d1818d0a4d021e1088009010e06ac003833711ad06ae0438147024d021e00093dd18fa08740d18ded001205dc0058df1010e40146734087810e05dc000804b035206540d58da300e606ec03680d500122fc463e8057006a51cc0f9870f0e2a0f843af81f5097e1ec416582f91bce3fd4663829e843b051c29c4211834637b400080871cc237c20fbc3711be1068e029814717e23bfc0d18da303ee083c07780fb01ee35cc0e385d51d8e4d6c34b8530838f070c20c8009216e115c9c48def0a1637cc1b0853d1ec103f607e80fb08322fc42f08e87038e4d6a107c00d136d07de0a380531dfe1064221816d0441071e28f8456838b1c5406680091ece37620d1c14700a63bfc03d80f92102106422181a30ada0654385918a8347014c77f800d21c5058e30c8966828f002c6f885071bda021c279800900024f7463e803528e61c443b08430810f000422f800fa7ba31f2005c0011cc100260438dbf000200246f885cb001e05dc0438dbf001237c42e58163031a06840d18da3038e37b40058ce7038a31f401780c5001237c40008e6d09aa37cc2538146838f172c283853921860d620b1c0871b7e00246f885cb038a31f469581531ae63ad40b183ab038a31f469581531ae6002c0048df1038e06d41a490e0838f121c2664163810e36fc0048df117e2172c0b141c5801237c404381a59b7e00045f88fa52992172c023816382c6461429c41638b960d6426686f32239011e2e5800fa122082a005c0091be2021c6df8163038a024c0058e7b18f9002e0048df1038a11fc6f781a5010e36fc0b1818f1b46067c69580f3034e05dc5f881531ae63ad4023800f2326406c6f98deb1bce128429e82d1019e002a0e2c1a5001213346f841a5810e36fc0b181a5001237c45f885c682c700246f880871b7e00043958fa118fa015c0048df115be37b40438dbf0372073c0ea81d303a2368c6f98deb1ae601cc0a98d2b20562bac6f3847f019e0b446f7841509421c9c62a400f83a23d7428e8cb7020616240074047810e36fc00081d1041e071c0e28df31bd63d7428e8cb70796040c007c21d0b3d00260048fa1001212ec0438dbf00022fc463e800f008e34ac575819f0ffe3eac0b184211d02121425791ad039e358a0b1c04b033e2bac82c848f0a0a1fdc78a8fea808f31f40078ded010e36fc0a98d7303a214840fc91fb004e011a044ccdd0541011e5f8814d102a117c22b90e515e1003e00480871b7e00045f88419001e34ac0a98d7303a214840fc814d102a153c9a18df71d0e192c6fa400f88322bac0cf87ff091a46b405e90570a0e02247008517024e3a248e5400997e2003c6f680091ae6011c05a80bd02c631f40a98d2b00a6141c20c90571c023a3422a85170baa27249ad8d8a82c7021c6df800f1f6637b2023c00f1bda011c0048d73010e36fc0008bf1235e31f40a98d2b02c6082481a8e5082c72fc400080871b7e003c6f680470012058c6b991af18fa054c69581f70a0e08442c2814e8423011c0438dbf080a00246b98bf10002003c6f68163235e31f40a98d2b03ee435410541f785ca0fdc1ef8209268a39420b1c3630002021c6df83f704120e94728856717e23e5a004c0871b7e14849f48d2b19ce4e5c6d1817d03a20524077800f1bda3f647408df3001237ba023c00f1bda021c6df8fb3001e37b415082990bce015463e800d010e36fc5f88ed11a56054c6b9841903f214846b68162801f0004007845f08ba31f46fa806d052a0074108400f808e31f40078ce682c73a1c22b404799ce07dc00b801d008e01146ec8d2b043e37d401d80871b7e00049a081bf04be1d8c3d691b302c610c212fc0cb010e36fc38e87bf23fe131c0bb817d0b5618ec6d14235a3f635ca10fc2950423379c32791b71bed07de000806c837f127c24e8df7199a37ca0b1c013022208d2043c001010e31f40b18d7302a24f746954163a252021c63e800102c606fa0e6c001037f506c7ae8df31a5600048d78ded007e368c0bc8fa100da339c00e80c71b4237bc7ae8bf10a4205240a580bd102a3e7a0b1c08718fa00049ee408783ca01740ab8d3d1a5603dc0438521202e05241d080bd08b1053e0068126828f36846f741399d0237ba044c6730cde141c75c408780ba07940ab8d2b1a7a03dc18e901680070acc1574001815a02bc000866f043e36fc0018ce701b231f40448177010e055c49e8d2b062a012c13140878006339c06c8c7d01ba379c0a78df3043e36fc0438df1070a030c09e81391bc904f602b81c1093a41043898f688273000c67380d918fa015c06e8de7029e37cc10f8dbf0382021c6f885ad093a0004339866f0cea030c5f89491071a368c6f5807307c63c1a044c00319ce) (ReplayFast.packedGroup 6 0x16ac6d181790fbd031e00082d1059a0b4c6f58de51bee01f47d74003814a0b2c0238def008637b420a800b1a5600fc09281c100ee002407893551fa2031c63e817b19ce000c08d8de68007084c1438dd9042e000c6f2411b808e37bc00082d1059a0b4c6f58de51bee046c25685ab09a9031e74587150271010e0b08d73001634ac0d193550e6a1d740a380090086027c65d85ab02f6339c24484cc808704940b08d730346002c69580f1008e37bc25081c100ee00245f88f0b018e03346738c7d008612246ba8d8e8347142c8dd4161808e37bc09284a1038201dc0058d2b00123e9463e8031019a05846d181d71ec605fe03d8001059603042568df705be0b6468a8dea82c331f40058d2b008e37bc8548124828f002c695817702fe2b7c673412580d637ca04dcdf300024b52043c00b1a5605fc01b406b8002002c96a851923d612d4229842300d6550c028406b8a3212d4229842321be011c043806b23be4edc2cf40878a3214da035c6c10135011e0358ce7008e36fc0058d2b02fe00dc2538125028d01ae035847f1be2021c6f680091d020584387947301973e8463e406ba8d6011c6df81471be203540438ded001237cc24e81c10b5a032c0fa8177208e31f422f806b098d032e3ac81611d01011e000804719ce032c253847f2329032e6f880cb1d01022605d8df118fa034402b8001011237ac0e482a1037e3e44a7e8de481df002c69580ef01e208d2065c0871bda00240b0870f28e6032c63e41618e6214640dd8df28197011c7d08ce6808f011c06581a31be1011e0008e810a4235cc28c8df3095e142c0058d2b02c205dc0be80471b4637c424e81a882c33a040058d2b010e37b401f81c4810f05840438ce682c3058474041a38002068c6df80cd018e31f477e8ce6834712bc2e59246806f37c4065800b1a5600dc00481a31eca31f2043c0871d01068e0d18df11bda47fc38c87a7038e3a04a938dee838f032c0058d2b006e071628c8df3037651d439941bb801634ac004850b0a4252246b9413d8b9604f46df41618906013c20d800921b250e40fb40878a16002c69580090002021ca3585211be635cc0e5938f1d161c546de8160810f51ac0008df3037646bc04341bb895e3a0400081bb0b9e14ec0e287051be10716285800b1a560024000849d0a4235cc39d84c30b5a06a46df8ce7031e41520ddce810a1612bc23e84831be2339c065849d035206ae2908d72835301c40058d2b0012000407881cb1e164e3c1658733225e1c6c8c78dbe810f31f4a358e810a16002c69580310012368c0d4847d090637c42908ce7019635cc0be8087010906a685b841b1d0200042e78d6923863f3c22184411be20154a11834706dd05ee0058d2b26aa1ccc38d918e824b002c695800108fe0494673871f018e05fc3af813d09a9051e253800109a104f600485ab0b7207d40e08df28273002c8268d2a824b002c695847f231e339a08dc00100fa39dc6f9800b1a5600247a484ad1b7e200c06981c11b4605e429e81f5285e32d207ec53d2241014602884191be2114c05e811b01fa37d208dc05112764d0c08d812508820d1c3108b26824b1594249411b8832013c8b340fd9d9a000432b864b1bce1e546fb40519bda16ac6f880510b7a17346f9849d023631f429a82dd01371a5c83140519bda16ac6f880091b7e014463e802f027101460058e8100a235cc89481cc80a337b46f88def01aa16ac0058d2b001206f48c68ce7203e05dc65d875b0f66549a017d4731ee6249a007c127024a0144742400b801e002c5f8809b005e37b402985070832083c77f93d501f61594249918b0baa3b1a017c0fd0002002c9ee8c7d0136339c01780c50b56002409e8df10b9616e46df8df30382051c6f784a1082a05ec6d181ab1b3a06ec0d487b483770f846f7800f08d214ec61781d91bd60f8c11c8de6835700243ae81a98e263ff20bdc17b1b41051e005800f1d0214a40a7413d80024f7463e8147093a126c6f9946b1bdd03f607e8def027a37c4000800b001e4f7463e8e8128d60e8c2948df3024e12740a38ded00a63bfc1278fea81fb04f46f880010016003c9ee8c7d0136339c01785ab0936197c0a384631bda37d40298507041e03f477f413d80162fc42e185c920e5026e000800b001e4f7463e800917e24b6404d813d1bb200cc0d48df10b9616e423f91831b7e37cc6f782bd056e03340e084a100ee379c6f282cd1ec506a60058001001e026c2b284bb035214a428384bc8353002c000800f0136159496c93dd18fa06a46f68147093a37cc2dd83f5024d06a609e800f00961064107844701de03dc07c8d731b46071c07e8cd8827b002c000800f0136159496c93dd18fa00245f88f15056a0afc0d48fcd1bce37948c18df30b9a51746f8849d1b7e051c09e8ded08c6141c49d8df4835316d42dd8fcc828f002c2d5811b801251cc7b987f8801f002c2d58009000205dc08d8ce7033e06546df8da30376051c6f681a91be203540fa875d0e2651cc00741a98236339c0d481f2828f046c67381a9001606ac000814702c346bc63e41478236339c0cf8dbf032a368c0dd800b0b5600240bb8df101aa07d43ae87131ed2046c673819f1b7e06546d181bb001616ac00481771be203540fa875f08c637d4283893b0389046e0a38ded02c2368c03d80f90832)) (q (ReplayFast.packedGroup 6 0x4ea0d1c1d30f2e06920bfc79710ea039c0bf81d319ba068c0d2d0e90dba08220d1c1d30f2e16340cdc4b323e608220bfc0e70b1a1bb42ad91cd0dce19b41738551096605fa0bec67b0b1a1bb42ad817d0aaa154433686e5070e4f4a0bec17d0f2e43a433694130346066c94b90aa834705bc950419b8b1a05f494c855b21fd05f6259817d0c7906461f9898282ff21d42c6912f02760ebca09417d8162002433694130f2e02ec0b7820882f742641a341619e4604b20a3c6ef227d04f6271855321564b2493541398d2a0df2095c5f10bd2175ca1a41259cfe0f44191411b8696052a07fd3950bd503f618e8a8881e71a2c8a540f1878e44f2077c0252041032e33d8e5c818f081c0ff83cd19620302052c1d315c2517c4bb409f88ba312a04dcc531ac10226087810d144d021e7d0899e80fb05b4444406b873e0aa41e2839880d3012c07c81950245019626e83b480ab10a46e040518052007412a4047a9162982021d23f284601547e3403d83a6517a01bc3b7229500be0fe80098b1a43a417991cc800702c417394848003005463e80031b7e000401b8ded0012117c6f8800b89523daa004c06b1be600bc0058d2b002a31f4018800900d206ea017c03d1be200bc0018dbf00023daa01ec0471bde00dc6f68415002a31f400480d108be455a017c0371bda005463e80471bde002425484b51be237cc22f9473005e2b8c3878571124900de20c80370a16114c25a8df3237637c42a79343002a31f40018dbf008e37bc0048bf101de00f40fc9397255a20546d18e870ab214f46fa8463124500f625a8df30a1646ec6f884990be635cc01e81cb002a31f40688df700ae011c6f780771bca0b6488b8f570f561ecc319857d08d900f625a8df31ae6072c00a8c7d01a237dc02b80471bde01dc01e870f0e261d0c2d08deb072248046d1403d802a31f4068800b1a5600c40048062806f002c695801518fa00c4004803d1be2034401b91eb1be63abc0dd4037808600dc9a186250a6d010e01e803708322fc402180652686014422986010bf210ec27f80b923ad0196021803d008e39d40058529008615942d580471bde00dc2008df70946000c6df8d2b17e2013c77f806502ee40c40c785c11b4632246f94065800636fc95a83a30b9a41d2021c043006e10046fb8065080214a4296881708a224ec22083471b9d0196004892c808700dc20c84530a5214b449d8441068e2c9a01ec001095213445f88001007a339c8dd84a9008e37bc01b84011bee128c0018dbf001634ac24380431ae63f642928df30aa213542d585c700ca368c0c8925280cb03cc0be87de8087000401e8ce70952011c6f78037080237dc251809b002a31f4062800b1a5600c400481cb03524e3c6d1873302fa51d201bc01518fa011c6f7800b1a56000401b8df1095246ec8058d73007a339c06292d51be612840e581bb03521ccc6d186fb01f900f62448a24806f37d400a8c7d08c62b8c0d58009002a31f46fa8463001634ac01880d100ca1c3c398871309763b340018dbf00024e3c1b081cb1b4637cc25a8089225d005600a80031b7e011c0058d2b001200047d98e731f4200646738491001a00dc47f817702fa044c6d1892b039e451c6d483d2802b0694001c003010e339c00a80570195005609280031be216b406a80471bde12840e08077001634ac004803d0e523d5c7e187351e3e05dc0bc8da3000600546f68df1083201f46b980430c8e37da03ec0010006021c67380151bda013c04c807901fe494c01588dd0722084c1528de4807b00546f6803d1ae6027c6fb82d300fa379a04fc419007f14842a7403d8006021c67380151bda04946f885ad01aa07040058d2b001200fc6f3807d1bee010c39987350dfe1d740fa817723623c546f28dd9042e00f2021c00b1a5600540218dec80fb0b2c001808719ce00546f6804f00022fc416f82d91bd6379469982b3091a0fe4185403f800637c4327803f1bed010e9aa850b27a100fe00a8ded000637c432b8896802b000c0438ce7024a37c42d680471bde002401780ca800704940e0800b1a56002401f80430006339c8c7918d0e3a15c439a93551ae612a40dd81d71fcd000e01f8003008e37bc09284a1038201dc0008bf1002a14840dd8d731d16016405580cd1dfa31f2021c03f008e37bc0218ded082a002c6958125094201f467380471bde12840008bf1002a06ec39987b308d101f620a918f256611a200ace5b003a12a4512848b233a1b0c0cd8014807f011c6f780431bda1054092800b1a56368c29e8cb50e9a1dbc62a4015a0e60262001c01518fa000c000850b06d6396a00ac0030a16010c6f68bf1002a11846fa84a908b217f43008df7195a0b7c16c812a802b010c001850b013e002c6958ded007e002400080650e2a1d7c2548e5b0846005409e954302ee00342774015899e13942994003808637b40018d73002a31f416580010952148472d845915c6008c23090091bea37ac2fe82df1bed00560018d73001634ac00a80f31b46075c0bf4015800635cc0638de7050e3764052809f008637b409281c1008e37bc0058d2b0012000403e8de505ae0b6410b8deb1bee00547d78edf0ebe01ec03c85ab199e07d203ec0031ae6031c6f382cb00fa03c46fb82df1bd607747ce40f1808e37bc09284a1001634ac12c8edf03ae) (ReplayFast.packedGroup 6 0x141c1b784cd0c8625b219ec2451b4e175c2ec82a31d620f0c38486f68037177c4d4801b1a9d0cde79085088653101c37b431b9f420c6c036431780564b8c091431586e6428a0a7c507029d0be614e92b114310bce19c8928827b19ec73585e520c901062cb800d2592010409e42f194064ae447a42df9a0e088216ccb77164e05b451042d783f6028a166c1271d9a20a46a442cb92060afa01ec40f007a35f215fcbb30d950af673f8396818b48b40628676856f19e434a86d6856b3a0472d8490856702c47af42af9c0a45bc59942a5898252ea138c447009e0b22131c05b286d02264698089132604444c0425f89d2391a12dc45708b200a44c2424f9472114a120cdc3072908d60068a6112ce04344e8416382c6258a119c2e706a9087e3bd8f12801f03e40c6800e843b1deca0f421b8436234447481ed11e1086e120858f12e5085e6b58c7502a6346a109c8d9122906761d8819c84230034523420f898216ba103c00d0701080e1bb800d0a5604620fcc6a10b2e13a456b9289063a0f5437491d30d7e1b0c88790bc83ef071c578417389be15f43e986908237159ca1441019b5a3b3a079c41d1ad9022e1d8808a81df19f458940c58202046a03fd4b900fd019e01285dc8093007c1fd40418abe0cf200ac10d2425004e5378af10092004c0208af9002a27dc09f8439085628dc34288090f8a1e1456e9287134d0106024801502da27da00ac9f7048a0d1c57c401395e229bc06285d525de01244cd863901de17c4079801305060a046498e1d1bc2033c02080670e221d842178415216e3882009caf10baa004c0b98297002a37845608ee71f4233d20b9cc7b193631fc56080410ed21d842178415216e3282009c0cf002637e46ed804100ce1c443b0842f082a42dc6fd4013859e05cc6f1803500264fda0b9c03323022b02079c61715e217540798293052e0a046ee8c851bd205cc3fe880b0d0a2be20b9c2330cb103ce30b866b1c1609f41128c79076603cc3428e4d102648d455440f395fa2a9c0798b7c81df175431c899b0bae19ac024831d0cf6091412585e301de05cc7168e0b1d9a09c40158dd1098905ce1b9828504e638347668a3700562bf45538b7d0d16452c8a88aee81df18e44cd80ef051609cc4fc8a370d0a38dc6548dff101200d49fb82cf0f0a1c3c10d857a81df38b451b89f8818b2bc42f785e90c460a241468277051e266c31c80011926382c70e803527ee0b3c009c70f0e221c043b0825b002610ba024c377063a42fc361939d14ca189c772899b037e07dc2f880490a564fc47ff81731c55012607790bf0c4e07dc2f585f106ee0c74361939d14ca266c0df8639064e0124753816d024e03bc85f862703ee17c41bb831d0d864e74532899b0c7206fc2f580491d4e05b419381f8809310ac6f0908127be00b40278053009233d46a58c9306520314a518ad281df42fc31381f70be20ddc18e86c3273a29944cd8639259e3b94193822125a603bc10189b703f1080e110863913360c9c07c81f989de352a077c99b037e14ac9f880ef1c5507de12289f683eb28dc35841f38462042c9148ff083af091423d8346839b0dcc83541c786063ce4122940680cb1f143eb8064838b1bac34a8494837f3aac4bd41bb86ee29920d5c6c30d82342a0d4d03d2921036e18183a9252a0f0c1b98409080e48ac37a80db031e149a0d2c907069e21aa0d1cc5d02a6066e6ad845f1aa5065e64189a482ff054c648417d8d76351203fc5690ef900be63b85b722c90026376858d0012318c0bf802f0cfa470c1c38e52805f00bc3cb858d0dda4a24191402f805e01fc006819711c61e5c03f80090b1a1bb4631817f282605f4006939b070e0e045d98e52832f01fc274853482ff01fc3cb939b09b100be0be800919621a7443a802f229105f600680090ed605f475681270cfa138c817417d82fe01fc00492f31fe605f4271853482ff156c2c6800d173e15540b7812682fb0034004876b0c6e16343768c6310ea504c0ec932f267205fa03fc00919621a74756852d0cf232b2004c58d001201fc9e6817d134104ee30d89cc80134e6c004819705e201fc9e6817d0c79002600687970702065c09d807f279a21d42c6855b001218a487f819b0e8a2e7c855825908fa3e9481b82988013065c03f93cd02fa409c004419b815e43fc5cf87052155002600687970702065c03f93cd02fa21d412c800927660302004c13b00fe4f342c6855b001219b42a891592a8643fa0cbc58d0ab6205c874866d283215420bec58d0ab6129c2569076827701fc9e6858d0dda065c264817d0cda1994a09918302760e1c373413b80fe4f340cb855b0b1a13240be866d0aa245644d0800d10ea27d409d94c90f2e411431e82f121fe0e0409e8298832f04ec03f93cd032e43a4256817c832f4f342c6855b0cda1544006817f8e424a2a0bec0090c7a43a209dc6ed0ab604ec3369413032e48ca09dc07f00121634407407f90ea1634376855b027605f4101818d28261554336800900fe00ba0bec55b0b1a05f433685510d3e50620bec797001243a4950863c808f28dc023817d02fe2df2062c0c5200642520bfc11102c505f651b8b3682774e6c0be813b0b1a499c3cb839a827705f40bf858d027602c405980e113421e5c00683810c5225da09dc1d30f2e21d42c681a30336))) (q (q (ReplayFast.packedGroup 6 0x60c08f88330a5620dc26f85711e9a1f643e8869101d9047e0c1819500ee01cc0da85430ade38fc845807103c614cc45993fd1b4a047c42641e38ade14ac34c851b115906d6379867900e61f643ed87d10eae005450e88c703c606d42958849223a226a0f1c4df0ae21a420dac8a5045a21320cac07710e614ac43b833b10dd060e096807700e641843ec87c721121bcc33c93110226209c88e8830823b1bcc33c807110f220e41ba88850316227488e884e822f043c45f88b5030622c40398375023a221c34a851b0ade045a0c1c0070a56060c096411d91820dd40068887025a0474458852b03072ccc41d816b8222422208ec0730afa045e349883a821f232c08791f50abe20c2087c00d06ea1bcc33c807300e2045c8fa83ad0abe047442381eb021e060c3a98ebb0f8e13dc331832d10e1047e0c58882823b01cc038812d110e47a44284117873e1bcc08b93eb1665045e0068375073e1bcc33c93eb00e221cc440818b075a2122076ca1d118d010633e85388057088c015856b074601040da8097003603b41bd802b0ad60e8c02081b5012e2c8a076c02b0ad60e8c02081b1080640a2020c5070a5200ac2b5804126d24bc40764041822e14ac27083a3005636c408e811f119a010208fc52b0a5204741b784cd0a0e15ac08b81e30046113c31c82511b9e38f49d389b2823b047c096811d004600ac2b5801b06463c9c1d1816b08960af20b5c02b0ad6006c1918f2700d60474014852b26f61ac440487850a0e042c27083a31b620c34339832f046217bc227862904de49e208ec11f022e13841d1802b1b6215ac00d867d06460e8c9738041232636aa076c0970d0e359206ccf2100da03640d9402b8a5603b403d802b023a045c36a8f9b00f60474227924481db03b4015818d032a047400d90e100f6078c1d1863902d60944113823524ae0efc4d98e2d1b1233cc7048dcd1c36389402c81bd05a6470211ac16b044e03b4015818d003643840f182670469089e29480ed005606340ca856b03c60e8c266822721e63fdc1c8832884cf01ec0b5825101da27ba128c5110c5108d631c8fc91251089e075868682d7141c01540ed8a52006c103802b032a0c0c1d182c50036081c01581950606063408b807b0cfa48ac480828b02ce0e4c154816b018203b426684332692147c889416b80f6006c0158117040e0654915844b120100ae2709451083200aa0a1cfb300da03640db409191de0c82015c22300f615ac1d184e10cfa05ac0159083012e434417d901b028500ae0b582230a5201ec2b583a309c219f4113809106ca00ac12882ab05be0fe4160422784460c0c0b5807b0746240416442238a5614a47c181e38a56008600d83a300420c8c3778ff7163a091400d802106460e8ca69402185b20082091c245223100860108519261502563018b2907310086294801b040e08347ed81e30036081c294820d1fb6008404a800d1b8601ec294820d1fb6491409180f9044d048e33e84e124fe00340919081046a346204ac52909c2006400e81e30ad210ec04a8497258e0bfc34340218a523f6c106801b040e503401082230a520cf40f14223804214a47ed820d0036081c270877703c500862948fdb041a006c103800d0746008411192451b86078a113d0a516ed0086106802300f2008466a8854844714a47ed820d0036081c0068223044e370c1338569058f10e49e242279fb6083410381e2844713ec5bb41e3899a0dbc6e441439eb60b22010c021003e0c5a024c33102590106015924528c9006e020801b04a60c7435384e10cfa3a4421289a88083006c121826b09c20c7433e90e70746089c7fb8349003e0124163834b08a219f4353831d02860db42b48dd107d614a4106801b09c203e400f83a31fee439c111852b0dee15a400d804107b649d404781e2858f0c7433e86a7044e0e8c7fb834904d6050c1b685691ba20fac2958529058e0e8c29f86f6809315a418e811700910d261138569063a4afc2948d90844f094c591401b844e006c2959187163a2c9a00dc3a31b4e006c18e82270d4e138433e834905820b2402791bf04d60b1a1a4c3a31b4e006c18e826b0d4e14841a44365888a51421aac29306c90b1e3538143131e0e441b6422b87aa1b8a00dc2530a5618a400d83a309c219f4353822709ca094c18e8e910bbe08ac1638777063614ac29484550a423a3c4d9890712c9006e1138253063a1a9c1d184e10cfa3a4420f94512046006a1a4c45106da0c141e8422784a60c7435384e10cfa3a441aa8349044e29621a4c31d1d22148435393ed06da14a429583a30cfa141436583eb06910d5618e84251d210d2e74883bb029d0cf62b48fbc84a70c741d18e910bae0cf41228da70696050c4b782530be20d54025829322310d5618e8e91048a0e8c6d3834b0286094c1f4833d1e520d4c35390ab01f90d2e18e84e1019609141a58ff1214a14ac593434b863a14a41d18245067a14ac35385051eee41d42f8828106e60db41a4c3d50ded0cf629583a309c209146d3833d003210fc294812b069241d4284804b2456446476586f6869314ac360856903ae2c9a19ec3a3048a369c18e8e910bae25bc0a190a3067a15a42b58505074e0e444c7433d863a13840658e910bae0e8c1228da712de14a40a190a31ba20c6c2959075067a09f42f8823f1ffe) (ReplayFast.packedGroup 6 0x31e50c838119620f3434e820b06921bbc1d4837b2206205c2c993af118a031c18380c1082209cc58e837d08dd0dee46283a9070232c434e86ef018e0c1c20686df279e28fc5914307a7c20c1c1bd438194320034377838107523fbc7fb836a87030d246d283cb1d2a3e4a105c36f0d3a082c1e58da523ba17fc937851d1559082e1c3838106de1a741a486ef070a0e24149839f079206d489e9211041626f404a4389a59a0dba1c3c00d06d50e061b78381163a0e1614692cc87033664354836f0aca32c4a2685350cfa3a4c50c437d99620f3434e84cb265e0dee2c9944686df1aa4314436b963a08c452f8e4515310d969bd8b1d04623c8c54c435792fe04b21a5c12d1c8a27b21a4c3490d52002429c434980121aa41a485970a6d0d262ae8f5284cf08541334343a2463e9a19ec6a107ba45f437240d3a4c247e425283b7061e1e943c5870d07ca0f9c8fb834301a6070417d433ba97645047614335847e3ac40bd426384c60ef2197c43709a50ca611e8ed284db27645a18b3e847b08f413642bd8aca466a131c79905790256377869f073e4c2c52483c9167608841eb859d02ea4adc04a406f80de098a193c06f25950c8603787b6862f01bc52d40a780de029a17fc06f0e050bee0378c5e85c301bc88b42df80de44ca162c06f0df102ae03780aa857b01bc39642ab80de1bf2133c06f100909460378f24849301bc3fd4235867e004a115c137149d089e11381eb03d22ada113c91703da25420edc1d903b6499a111c2591fd9078e0f489ba836f287458a41b5a62a051a0d9c9c525262cc20d8c6ed03ad066692783a30dda1a841ea92890f02447c2c8887a832b2c1c539892f22de2c020c9c347260625ac0bd418b82222bda0c4c6bf0d8e10347da403f8a4200fc013948d06ad061e2fe86288307319c19a931c82d710847cf4167806a413a062cfb50189047e9bd8b76823b07c459941179cbe03941b540f187560f1c0b380f1036206cca018d392939043e1e486e704b2051a04ac17500320252076d0f70b7601a48e1406580ca119c3f5907c81bb2b847cc40999fee049c04b93aa80e703e46c54071a56a0b8404c905901ba1032037c07100de1ac49bd806e80e3230c4348dc110121d44039807101da214c8368189021622ac03f88a081db05b44504077848a036a037c0ed00de01dc42e406f80ee01bc006885880df060c03b88cb00de03b40388327021e21940f6882b041a04340c5885b06ee01cc0388cdf1b3601a468c410f80ee232c037852f0a5a045c42f4077919601bc08f86eb021e01dc1d18ff7108d01de08f88cb021e1bac08e807707463fdc44e407781da064c465810f0a5601cc0388077112222342b884df220e07ac4174077823e064c465810f0a5601cc03b807102d622c426f819882d701cc03b906703da1d3c3aa8ec50f463adc2a1410f801a04b40c988cb023e1bac34a800d023a19e403780ed00e601dc038816b041a049c08788a91666222c419906703da062c086874f1a1234744408ec507124c04115410fa50222d4087888e82d70474037884f109205ac413411f823a01bc076807300ee01c408f88b910ae22540ca88ad09ba061a0cac8cb023e01bc42b80ed112a047445c807300ee01c429588b309be061e2a281e91079047e08f811d119601cc03b8183032622d40da8b33030e1d3c76285470a5622c20c3c11f0326060c076889100e601c40ca8186836b22d4076889100e601dc03884dd033315140cac1e91075064e46188cb0de20e8c7bd88a0830701bc429411f80de214c076811d119601cc03b8071023e22e444a81ed0a8a137426f88ad0a5622ca08fc00d023a01cc03b811f20ce1d3c762908b116d047e08e80ed00e601dc436888f21161f6c3ab8015105d047645080ed1126157c465806f074630ec42988bd03da419c3ab87f324d22262037c8cb01da3104037410f98d220e203ac111166501be110810f00de04745168e9b00ee01c403a8f3119d612c415483911e5a33dc67e8e6719f61b3c467411d80de173c0878071023a001403783b100ee01d467584b10722059c67b8193023e448c0db8ce31146065467d81830a91065603b80710d9e33f42568cf90b5a227a08fc10f00e201dc258807519d60e4467b816700de047a0c9c4b1076219e403b80710dd64c8c93386cb0326338c0c1c83100ee01c40a88182823f01c403b807519d63dfc2d28cfd19f61b3c451411d823a043c258819900ee01c41d88679023e1b2a08ec5cf00df043c1d8856102de06cc891806f22c20472037c06f02de12c4039807500e2334415582a9036a00340378e9702de12c493290b1032906d62b083b102de06cc74b8a2d02da11c42399205023a06540ea8f990f72380477841958ac20ec40b781b31d2e4d3c2a98c3d0cea0b2466e912a823b0ec4295811c83071474664411f8d7233ba08ec5610366470c0ea8d16821f025c45040ed81da043c465411780e601c441f882b10c20924836410f800e14bc0398071021e21cc419811f10920dd48f48880821f001c33c810f022e3acc4204117800e043c08b811f104d045e003810f022e1f2c3c59321023a047e1d59330823b0dd442241178222422429686790dea3ba445783ad1099043e08787531d761f1c0968113240d043e039807120da04b2076c117021e232c0068073023a)) (q (ReplayFast.packedGroup 6 0xd4074803f002600d4362867b0d8e1afc33c867d0cfe0ce429c85cb0176319c0c18127013203e404584d081d319ec33386650cf2185c4d982730c2900d601a9481181d00d65c88035182a00de2308012806b2e4401a80f101d219ec33c867d04ee000425486290a6a17cc5c880031802033c60b86650cd21afc28585190a421b846098d0d178a12940e582610642148c606803718b62ff2074c0030d8e1afc208800b81d2002a0bcce6516e103c6001867b0cf20344150861113663052068c67b0cf2061a020c46108ba2e5a001c003291900de1c08bc4800700dc001830904f209f460a8ecd069211447c586c50d7e02dc0fd80f0806f0d24228800314aa02d4020800306120c0436386bf006e0cf42d581ff01a20a241498be3172202dc2058bd702ee40247df40d18082000c5cd8c1517f22f7429083f1019a2f348ec8c18806f0d240018309060202d401b86670c2e3dbc9a640bb8176118411a40bb842e2e4c0ab8bb48083000c184867905224f7405b80411f424ed205bc6c50cf61b1c35f867d0cfe049c16540378cca1afc48540038cd21b1c01b891b0692000c14a827d052600dc05b85f30a161b1433c8c1100822e4400080d1017630342fe8521182e2f1424f8260800700dc1a494ad0472000c18580e302f202dc0098fb5182a30442318b908007199c33280bf000505e611c94ad0cce1994075825927020c2a05dc23905ca396481283df01d63ec201bc0b706921b1433d86c70d7e19e433e867f006e51c405d81d303b207740f08179040e010416b8bd7178a1744179943302a24da41ab4179806e1afc1a480b728e202ec0ee81d903a6185c1448293052a19e433f8041178a2f8c5c88bd7179e16ac0aa8033019a4cd44b6812d103a05e48b640bb85fa4ac465983de806f00dc05b8fb4806f0bf418283490d7e02ec6318acd1d9a00dc1448c14817702dc05d8c0d0646082219ec6790081082633d867912262b2205dc3230cf22a7a05bc0b7028a02f405d80b506921b1433386690d7e19e433e826b1a1a51b419e829319ba07849a685391e5a174205bc3490cce19943348209016e02fc17282e306aa000a104c3490d8a1b1c33e867f06fa039c104933b08a203021bec67906fa010436286bf0a3217421bec6c50cf619f40758f9d017232f4268434986920dee33c867b0c510d5e09382be869319ec33c83491b260d241ab837d0cf218e41bd4381972205545eb437d8cf219ec4d9437b9b9e30b21abd4710cf619e41ab9007102e26cc60a82d705220f7412c831886af19e433e83490cf6199435f867f166a29845b38ac918d225b21a4c67d028e4dec31c8c2d0cf62dc433d867d028e399218ccc271736004c7db845f183d08d65c38b85171100de3638da72959004e01b801280cb15cc03241f78d2e10dc92293f883631dfc3248fd28027004c57a403783622bc42ea8fe113ed004e4fb801303ee06c2009cdc1002600dc4fb82350f0a06c456c8af114de269c90e93f308722b7211ac81f00260c6453791751549004e11a8012806f08d401b8013867e0034009812c806f0c6434589f7046a17cc537800d025a06c44cd803703ee2a9201bc77f006e08c417b844915b10c6657d823593ee06c457886eb08f62b620d8caf906322bc44fb8dc103622bc456c82bd046a0c8a0f9cf2303e645b218cc9f715e22be4006831914de2b640b689a705e22b7400d853686330034096937b1e4645b456c8231021605b47b689a705e22b72120cfa127ba4122069d17501a5046e37a811a83333b0c8a082a4828f09040fa88110fca051c0cc8051060e2ccc55789b503da49a456e4307801a051c183812d25722382183c00d05e34a4c09642e7874635ec968425598a209520a3c00d028e01f402a41998332090216bc207182906660cc82ac856300344ee42ad801a051a138c28d0349023e65886ed201a3634004899d265e023c23c831884830144191420b953e2d446bc9248836b13c43c941758146014459340a38d2a4bfc591405180a21bbc0eb80a2828f0bc409640dd88d605ec2b48ff108720902051c05113f6320405140c78baa3f1c2f440a381461bbc1e486e30a3619ec1cf834924a22922051c00d06921a849bd86810d5620243e2866b00a20d2c50980a30462042c0bd86d081474dec3508051001a0d2c4fd823119023db41ab40518dde014405183cf161a0b5a051ca1901ba01441a486ef07924dec05181e5040205d47fc80c70dca15bc84984d711762c6c82890f2818f0d2406e8051018e4dec377814682eb014406380dd07924dec1a486ef021e051e332869f0d62395c40387cd16ca0ab453a40a38792014437783030145043e37284b90dc50376028884b040a286406e810f23ca16449f08146821f014450c80dd040a212c37785b9021d03761e79352818f07d440887e51b4a15bc02883cb07561bbc6eb83730eca102c2c290cd10cd01461a486a90dde031c02883a904161a7c06e8349018e01441d4820b0cde3a8483c869f163a0ac40da8f8702e9082e37783d71c6103767fb88010a6101c695d827080a300344ef805113d223cc561897c80a30f2c6d2820b294a0b9c02880dd19c101461e593a5018e1bbc0068051060e007421085a300e21242183c0c7274a1152028cb1d00a21152173d1dd05ce0f2c35080c70dde4b42105c7391869) (q (ReplayFast.packedGroup 6 0x14d413f934d022d02de35f8047000600a4362867b0d8e19e460a8bc5299202ec17982bf02a22f5a023c67b0cf218a42f98029051e0a5c14180b6800700a433d8679008e18a414b8283051e17cc01a800317c6305c5e28c131822300400082d3094a072c06b8266816f00a40018fa117c630040008c371749011e01a80290d8a199c33286bf0cf219f4a4680470c2a114435685390ba209a413f81fd016d011e01a80030cf619e44d98c2d1812193c613404183161cf201ac041006a00a41458fa100061b1c164867b0cf2286a020c0350052000c36286c70d7e19f433f81470082079414580c901a23c847d082970592011c5dd40d18cfa051c014805d0cf619fc51b8b3912d2298c54d811102ba1d0479940c98c5600d472683b30052010414580e1002601b47d08019052e09fc06481af0c3e000c5d48c0917d62fe47ef8bcc819300a400186650cd20cfc51b877906d9011e47c8a050222278a020c0130c3e011c020856f0cfa051c3158e4b00521b14363867d0cfe021c4724047806a004c01486c50d8e1afc33e867f010e011c14b861f17750106020833c814f2ccc46d812c808319f401a802900061b1436386bf0cfe174407293dd051609fc7d082410592239c5d88bad175e2a84002403f81ca3bda01ac0290cf619f401a8c11002600fc22e946f181d00fe0018c01005219ec33c803f182900d60148003180219ec33c8035007f0a3c3148be3050617cc0008c371f422e9201ac6790cf630544d9802901ca000c30893408053004c01f8035000619ec33c8041171a00a45c980a7053a2e2c31485f3186e262c5c140a78cf619f402080291726106495d4029805201045cb845d173651e40148041172e11745cd867b0cf218a42fe8b9d093e17cc01f80d7006a2e34001867d05322e2c04c82fb170e072c0de8b99171216f473e4041807e00d401480030cf619e433e867f290e03245fa80d11836010461386290be63044146809917ce2f24a3e8c370e022e9c3878f6702a605540538bb681a3032433d867d088200a401a8bf5007e1b1420c898b2576462c5d38be70be630da064c03f006a117c23180c917f22fcc200864f17f5032622f80c911f60a34607867d1275032601f82cf08be00d401480030cf619e433e829d0c5203245f28419131610048f580991c022e8c5f68be9177e2eb424f81cb1e0103262f982cf08be000ca4386790cfa51f43b487011df61c6c3878f67019217f429a8099184214645e3849f05c23072064c0c90cfa19fc33d8caf08821b144c58493000a14840a98ba0807f00d401480030cf619e433e8c05171e2fbca43803f0e1e1c04009845f08c6300c604893b080218a45f0947f284d011e33e867f024d00fe001873718061b1433d867d088210644c58e0109262ec4584852102a62f0a01ac029006a19ec33c803f008e26cc61340a7824e067c5ec40478502304201fc0e905020344001803f006a19ec36386790cfa19fc08f8e4106a6029c078804702c60b2432b80030cfa2ec45e18e63033e05545ea40a7800600a4053411f81d20a040688003005200d436382c101e2029e6048319014d03c633d867926f6286a074c00301a200d41bd82a281a3000c1398c0104e609dc32b8c14807f03a45cd8003171e00a432b8b96806b00fc01a80290c0a184461380a78c9e30b201fc035000618146044035800600d40148651180900d6014864d0cae18446144029805219e433d811e805300fc01a80030cf619e40538629069a0a7466980291cbd029e068816101e202ec01a80030be6060c12380bb00060a0404c80a717c22f546058bef17861294a3f8248814f015c067818717a22fb45ef8bbf0382129405382df02aa3dc20c3c187094a12845fd8c25186e50e45d54187819e061c5e98bbd03960bea0c3c0cf03820bec5fd8bc105a609220c1c00318122fac5ee8c2d01320b4c2528249179903460688f2f007d03460b0856f007e00d400186650d7e1b840c180d10699060e0b0856f0cca1afc370803501a212b4001829d02f318443ba802908a9058601f80f1006a19ec36386790cfa05e40c18161028e061c25590970b7213544de8a1a830f199435f8c2b01a21b820c1c03f006a000c33d8679016202fc17582ef09aa0a742dc862917ee2ffc2f982a682f302ec01a80030cf219f419f834d291e0a641a785390b72301c5ed8bf70fe22f2a0b0c0bb000619ec33c816102f230ac5f48c0717b618a414085f317ee51f4380870f28c641340aa8bb91eb22f2a0bcc6790cfa16e429c41618006446c60981e107bd03c605d8b9b17120cf42dc8b9901d2070433d8679173618a42f980351716000c5c78b8d186e0c9c5c184a128722e52074c281172102ee33c867d132100fe05d803f006a000c33c867d05460a7413589910006062205dc03f006a000c04c800b0cca19a4302824706da062204cc6790cfa148429a403fa1be00fc1bd8c19185602640018c09173600d45f582d10d8a172c5ee8a33216e14846118bcd0942092204cc6bf007e0dec60c800318121b1c2e5840d17ba0f8c33d8aaa807f00d400186c7007e0b24045c0df1cc100fe33d8a18806b520401a828d01162e6c14682310cf6199c33286bf04e600fc616861521be1b840bc403f97f2000c60486790cfa19fc01f8bcd0a72172c5ee81550fe205844b6408b8952) (ReplayFast.packedGroup 6 0x4a82103c52d040e008c229420784661a54060859307b2473209dc13b0025066e0cd8ad1040d066e10385b5253214b42b38565208e2c542fe9270813f066ca59809f1899066e0cd8c4e840f1bc40c141ff8a5e240a06fc5b901be403c26841f78baa1884a11923f01fe07dc7e341b58222210a001c003036907f600182ec83f7000c53341f380062bba0f1c0030f51078600189ac83bb000c8f641cd80060fe20e4c00319590716001860e8387000c87641bd8006533a0dbc003270506ce0019236835f000c72b41a9800640c20d1c00320390656001935a8313000c88e4187800649fa0c1c00320e50606001918282c7000c8df416180063f320aec0031d11056e00186ca826b000c33b4131848a03f2097c01313de047e254824e802b03f40068015046209141a5408b8116124a07ec015068e03f408f817b1ffe52e4758411f802a0d1c07e816d055903f600a834701fa11ac2b4832f058d03f600680fd025a2a0c4da8ac3128503f69bd800d025a2d0c4cc8f4122d900561918015143103a60018eb2802b001c1b5811f00a203f4074800700261a24770801510121e144e340159e8e017c77088090ea21a0c097856909c61e442b7855302be273c00a8964825f01444818fc11dc220243c2924d1495047e07e86a90a7200ac29b40fd8dea03a4068836481e31bd406840e9800e297a05dc69b0d7902ae30d801280bf2d5c509805f02da2c5a04cc26b0d4a1e0202fc9570026026402f8b5900be02640558245142902ae02f809901d202ec0068b190ac6370c21c846b278902664e280f1021a03a42d58725013207a48b189091eaa1abc5618ef905a22024403881106220c4c3a887cd0e7e056c0ae8159235201840e4818102ca1d1c3a587490e6a1e640558141078215fc8ae409981322aea078c00d00be295c05d80f10216294c00689dd00fe2222078c00d138a026451781e901d216ac02f8a570e4a1abc408873f02b220243a8818501ea057c04c800d145e03a42d587250d5e204c3d283e703923d5416883b302ca1d2c3cc80f116c20f04803822a81e302640068a2f01d216ac39286af10261e941f383b318c228a489689dc8177271402f800d01d216ac04c8717017628bc52b8a4303d21c940a38ef50d5e2d84404881118c21d4439f818502b2070c07a92f902c902ee02f81b316bd017e074852d00be02ec29780fd03d226bc07880e922de265477289c281fb03a4296805f017614bc0788099155e45bc5358ee5157102ee04c81e31561017e07880e90a5e02ec00681270a5a026407e86bb00be2cac0c5873d02b20574097805d06ee2a1c1878daf085611846908fa90345017e04c800d01d214b4297812701e202ec07e85ab02c2015c02f806106ee047c39e879f0f9e056409b8131026a29ac53e8995226a4a8c32d84db0f861f2c33083110eae06140b287470e9a1d24155879b085a105c28684a10b0602ac1dc83e682c3026400680e90a5a14bc09380f1017603f435d86f102ba1cf494d811f81761e1476787c5226a29f207ecd1925423ea407e8c49235639ca07ed05718c903c600680e901e23b9452940f1801a03c45278099145e261c0f480e9145204dc2978a430e2e4a7482540f18a5a03a604c800d138a03c407480fd156e04b45a9811f0d2a1bac11389511d861e143cf8a0d07ce0e8c09f83b307ae4b4208fc0fd01d2003409689c501322adc5b0878712a103f6006812d138a03a4574819912ad03a60748a9081e30264074832316bd03a64e2809915762d5407480fd16c22d5c078816107662d7c18e912b24a61a6c08f4161800652bc0f6831d07ce3a7c3ce8e4916be2d7479a823d0c4217547528b4481e307b450a886301e20ecc74f81bb142103c634d831d01e20ddc361898d06cd047e1bb836681fb03a45af80030d420f5418e86eb1d92499c0788a09221e03f40e28609035103c685f8a0e81d302645aa8abb15d207d440887e5098216cc0f689c48133026450940d180063de204cc09901a21bd41e181cc81a303445aa40d78dea0732068c099063a0f0c94a9253062a03445af805116c219145a240d186ea0262064c18b0fd502ee0868111135d02de09c8cc4813302645af80b7001a02ec4c382f1148502ee0d980b7817602dc9bd80c900fe042c6e0916d1521032658e8231001a28ec7918a72817702ec009861f0562279c4bc8b1f13fd02ee05b800d26f6279c0f989dc816f2a3c9bd800d14a6270c8b6810d12a5026600180990a5e14b405b86f3032a159488240b7801a294c51d82bd13b9026604c8699019202642958699001a02ec05b92ff14a502de05b8013054a06643f5818b14f902ee04c869925fe254a05bd2ff1385026605b80990175032697f8b52817706dc5b040b7802600345278a87168226ec0cc89488133003409680990aea1b342cf85330de602dc05d810d132a04dc1cf837f29aa361a05dc575002628741078954816f02dc497856923e902de2ba868d016e265409b8ecf0f061f3428940b78aea1a340f58e051de6432c3f583b30ea21e14909832d02be0c3489589e681331bcc006812d13822a344a8830f1d8604dc3c18b730f1a079476083b3073e4c62023c6a701f9010606b81ef0b65000e04c8002806b01040ae402981ca4b52001c0030cf219f428c8534800700d401486670cf219f40018047016e))))) (q (q (q (ReplayFast.packedGroup 6 0x2db202ac10d090100ae0048a9f12da4a540af802100be013400d8b8101fa2db402a802b167a019459340558012008402f83e100362e044648b51026613d461f81ef03ce18bc318826280a300240b6810b00fe35e2010c009000e0b644eb8009009a0ea40fd8b6d16ee0084025c009153e04b44b680498332004a010c0770099006e004800d025a00bc00d8acf0096008459e8049012a078c10540498012006c56783c90dde008409c810f008204fc0fe40218012006c567839f0dde3fdc0ba401b80120034096802107aa0c74026912b02be00bc4eb804b16da07b400d8b3d1af23c6c3a98ebb0f8e481a00dc04d0042006c025853680430024010804916d900860048a2100120034096802f13ae00845bb8d79153e2cf49f987890eaa490404090d705ee048a010c009001a04b454f802f13ae012c5b6804d00422d44702896c809b0024510404b801201263768b2700120344510404780122c9a020c00916ed00be00482d8802b10d42694009802a023c017800d03ea20243c2804b08724bbc00482310496083c0858048801300bc047804b0e5e15a400481f510261e9440887e50e7e20243c2833f00aa011c028800d0d523db406e85370216086c09689f311ea285c28581f9065a16c476a83e702b2010451183130aee15e41688250809701544fd400983ea20243c2805500a200340048b1d13c208c419888eb021a25d2004c02f0ac607d44048785011e0154028800d29721cbc21c8529009a042c2808049046205ec11f80dd0cd6002403c858b0c72288c7fb80992102012c9d184cb0b7204948e1839d071605c4140829305ea4cba04cc369146a2572047c055143101e601790ab001a03b202ac055128a2c7202ac00d00a200bc6e180550ad2046ca5a8901002a006c51b824527ea03cc2dd928f00be173437686c3011e0a2c0fa88071c9228cc7408099091e0ecc283807904e23bbc2be894c81e700bc2b48182811f00bc0288015003628dc02a824527ea090c2b48047001a1aa4079808f0b923ea4265818102c2373403682b9025e2b6c64894c30a0e055c576408f805e005400d8569146600bc00a8055001a01446e18569296a24040798a371c4a006c12293f50d4a09ac9ac808f076601e4727864f1c120aec24940f381e60154122836e81e700bc00a8055048600340288dc30ad2046ca5a936b003609149fa82370212083c64a82770d4a4aa49ac808f272e0ecc079411b805e005400d93f50ad217240c1410984ee005402886a91d3a0e843144055805e15a402a818281e707d44038a37005e01e440d856f2386017c2878b4a80f3014402394e480ab04c401780790876005402a826b0d8607d440987a50036011c18d80f3272e44b41d9834f158e3bac14c40f3808e00bc00a94b100f210ec219936b0a0e0144361811b02621a9402a80f302c6042418d81b704d628dc686876728da0ecc1c882c105ee0a4c38381a5123104c60178569002a006c519407980a200bc00a801b0ad20034740848f1b86396a02ac02f00f20052028c051005e15ac02a802b01df025c24940db8762025c7a8405580aa286203ec4e300bd0156028802f002a28dc0068193087208c411d824b041e042c96d812c80a32c8c03e89fa808f011c00a837300ee0ba2023ca19005e03bc00a8a190606014401781f500360dcc1e18811080e1f940f28b7916ca42845a5402f855a0154122813101b637041568055048a00bc404878500fa0c1c113832d0cba075c4038e4926f600340938131027e051c354863909d609b43698d4b1ac20ecc14080470a69089e156805500fa00347a141d7855a01540eb81470d521bdc1568055027e1aa41a88534843308647ea419383260d1c235882d0669088e855805e842f2b9c09a420f8ad24f2488641a38aa2017a0cdd1c300bd046e4de8b1c81fb046c07e413397024c945a840fd81e22c8a060d07b00bd027e0b68b0280f301e4129832f08ad01e6a57831d06524392017c1f501f9004670c8e150a7a36ca001c19b13f60044001852d0b6a47ac25e40038182189c001852d241e4a6400880130a5e066c00686f1005e153c25b802324ca4424473809e805f030431380030fda3aaa001c0c10a5a14bc001856500862c52001c0c10c4e3aac34a852d00f24734008852f0336002437885d11cb200bc09982732452000a099d30703460e0c0ad402f886a00bc75e40dfa60e0a7407981e0818314bc296819b0de2088a03cc6f125110046008852f001a310409340118d2a16e4060920f239a172c06f801100f20f649974011835a004403d932e81bf03042e185cb01be32fa060c19b0a5e002400688e7026608c4060812d22e60932060c6950336083c2dc91cd2532085c0608eab0a5a3c342e589070ca6182a099c19b018214b434a85b9239a083c94c821702660a72111c00d11e6281c59a89df22de4a244f440c18d2a16e48e69299095a483c35680e50181085e25680eb251a3afa107c5b9253212b431289a0840f31ac29e8c968337066c103828b051e3aaa104c3b12755081e10386f10b86060a103c52d162a32c482b923f0a5a2c5465883a30a5e0034229926520ae004c312809f0a5e003499889028337066c182819b040e16d494c8695239a12dc3648da7046603061ec80c0840f081c34a86f1017202f42c8810f044630ec2e883ef0762) (ReplayFast.packedGroup 6 0x189c0068903024e35146a58a511dbe50aa035c16f019252ea024c0090de600ac0038f3b0c4e073c035801102de25a45b489d300922a6a03fc00700562ccc0768009000e00ac59986f31e76189c0e7801102de24fc53f833b136100d607e803480f34d0ca248d4301fa3512035c007016d004600483ab0022028c78c86f313462862008c009000e0044102816f0de60624299806b00f201fc0768573014a02040da8933161624d2040c009000e1bcc0c48b0280ff00240088205000e1bcc79d81890c4e2c6a03cc0090de600441028189164200240088205000e14cc03586f3031207940b780ed0b661fac3e28b05262224e2035c201040a512c03c807f00d60202033c6270011004600483ab0de610441818009038e1bcc1d58411000e004404e80e327ba412414a8f3a80b726fc03340118012016c0e3802b099a1bcc7a28a1d075600340038f3b0c4e11040e6812901f243e403c90df216e004202dc009038e00ac26686f3143a0eac205841102ee001c1f0801d1e76185c313827d088207340e78f891266532c0aa90df000203f48db90b7229a016c6398c931916070421380d520b9073e1ba8008839b001c29989330a4231620e3c823001106de50e8008834b03b476e416f82de001c015853282df00240068ea88107377c0418e0682ab002443e92310d7632940aa8d94827715cc03240a581da16ba03ac56f0ae601e485b81a2807b01d409640078012001c28191f4800f002401e86270c4a0694003801503be15a4591403d80120dfc01e80a51afa47d2052c009007a43ec336837f1d5628748aa81a5000e14bc00a8309014a495ca0e828727ba1ddc2f88223099a335c0b780e9027204b4086813b139638a42d68dcc82df335c2668371030a388a052c009007a43ec336837f1d5645542978015014a50440db8223234e316466b84cd06e205ba0dbc009014a0fb45bf40a5801200f405290fb0cd619b450e837f22aa069400385f50a1217a46728b2506f100f600490fb0cde0694297803d07fe0fdc7c68396807b00240d2852f15c243ec3368a1d06fe45544bb803d066d02960048a1d06fe45540d2852f0de60c0c6bf80a520d5047e00a811e809b3a042298047004e01320b7c091030a06da023c04702c2071c0e6803702de31b20e6ce2f0a7a36da0e3c0f301e2081a0b0c16101e603c464c4161994600dc719404782c236e407e8046836f38cc71d80371945069600486f327f500d6088803482630024098923e8333002434b862126c648fa0c9d3432892383c07e8e10830b06144a78960830b15f40c2411d955e047410941858ae6252a0c0c625001105ee740807682f3335c711407780fa01da0bac501031a04cc03b40118266004407e8ad482e73fa4a1184408117022c26641718ce619bc25b86148083321c02080fd017a168c70740419b8a321c6c081571e0a350200ac52b002a0102026c1cf2875011e6dd8e3b0a7a38e200ac52b002a429402340158a560134122850502e210e42358015278905c6295804682df327429e8ca2821337546e9853d1b3d023e03c81088103019402f8081011e1ee2099c1331c3d02566ab8d5f0a7a3442015c095009a025401540e981d2352204ac37f012a159c78e81cd0b090256296852f143a0dfc0068095024e03a46a4816f1a8605c4a24817c82e303f416e8c4882df2874296934281d303a49a18d4281d303c4a248d44812b03a4006815f11ce03a4006815f012a071c481416380ca068a0b0cca7193e31ba0afc52f0011051e79f8cbe827336140a88dc88267388c29e8db482633b3427f85d50d2e10dc21f9245026901de03b81a2825f19c4270932c824b2d3c5ba8b6314ba258c5628575061e04dc6cb4123a68e176c26a411b8a6a1bc4087c5350b7e1af2085c1d523410426032801b00bd004e232801281fb117c009406180c2004a079c463002503c622e801281db1304009405f8aa6017a06ec55500bd035e2ab805e8133156402f408f8b2a017a040c59900bd01fe0b7805e80f3158402f40778aba017a032c4e900bd01569d6834280a3000c10e404b8dd60ada017c0030fc5008625b81788037165c02f4009805e013400480210036012c02a85290746536a025c009005e157402680210036060c37b85bb001200bc2858e81173d00be00d804b00be0024017852900aa01440b980d680a3013409f8040805f0134004802100360e8c37b8ff7008d0026026800900be008400d802f008e1bdc2af8182805f00bc023800900be156c0288065063a010403b83b3225a443c0b882a9265e187446e843d26fd01de03c801b01ba3aec3e387e7001a04b404c84f9065a0cc421586610cba08c42f88ffb0c2e035c04785f680a3014403c4009809a01e4004805180ee008403f801b00960edc020802f01ba020475d93f31b81002603c8047008200bc6e084dd00a2002476d80dd8036012c4108ced027e035a004c05101020e8c18e802100fe0ecc1cb815f20021d4c0c2800912d9035e0048b7c813300246bc40958012238a047c0091b9d020600489d680ff0024567407980122cf203bc009153d019600488cc80ab00245a8404b80122e02015c009008e0af45bb4021805e0024026804701e22db44eb8021067e0034025402180120034096802100be013400d8b81153e4a541e1815f12da00ac4eb805501ae)) (q (ReplayFast.packedGroup 6 0x3c2ea9190815f001c19940a3801e0a4400480071ab6003c62680370d7235449a185a30a5a148405f80b322460c2c048809f88f624da042c09f1669020e041802b8056264a041ca7102da279202ac00701ce0152039c0072065017e0038ac480b3001c48e401d81ea0592007c0070012017c039800f041a4a8429680a108b1003e0048059003a189c02c800f12663594479401d8012385c039800f1c4a3b3401b8c8d1f4239cc00c801d025624cc3b982b50d321af202cc07300be01646a28fb3191a00c40048fb3191a05dc00780830d6e06a48da8cf0810700247d98c8d02ee003c7558d71238e33c485981a7031e0212039c00900be01cc37880a10106437c88040a1801214b4312811a81070024039852d0de2017c02c8d45001a020c712810f0156237a041c0090c4e07fa039cdc900e6020c003800d001e04b402c8d4500be084c0898e250bf602ac46f813f11a1020e00480070c4e17ea039c00900be016403980831f42028479d8627028d020e6e48c8d019a01646a2803100be14cc285800f0a42456c6c2407380be14cc2858dc900b235140398c8d0a4236149aa8e8b0e2a4132039c009001e3e8405091391e76189c499405f80be00242978015010606047558073016d020e004852f002a016411191df00e7003c0c2817880b3002400780591d56389403980150a5e141c7408e17006e32349ee937725c224e4498892d0aea388a039c00900b23894007800d024e499403986970d7a1bc429985170106385c91f8037126632343b98093123d020e6c58ed101f6032a039c00900b2389400690df216e011422b80b30d324f7435e8c8d0d8200dc0b18e1700e604ca02fc009002a3a04297800f21be2c543b88e2280b30024006803b0d661adc00786270c4a437c85b8e23008a12dc3708059002a14bc3b84059824e5334499404588b2115400a92648077362c01d8ed0801f0114740800e8077002435985e10329003e004800d00b23724041803b0c86150402f852f0b7a003c042c13301b9017e0038045001a01646e480830076190c2a08533041a448c2808175031a042c06b40458012003402c8dc9010600ec3218541002a14b402281a100be1adc0ad405f800e002401d80830c86003402c8dc90a5a0054022819f224649940078541191a389401b85190a2e115470b805f02e6161c79840838a42001c00480591b9207449cb8149004e040c041852f2246114a041c0591b9214cc2de85c500be3a040994059801a00ec64681572462351407b8f5d0a423a049cb9203026602f40cd926508a50116003800d0076323410681271b92055c6a2403b80120034051808302723514022803b0a5e508409380f90ace0e9406c403b8012035401d862505b900ee004800d1f4233c405180830272351406a85330a0e385c01d85010a0a011492b8e0727ba030c05980af0d5a361402c8dc91d56169c7118459049e3a0434b821702ee01dc70f8133010a12841c78719062e384206ac009001a028c04181391a8a0054296812701aa3cec36086c3010d035600680a3010604e46a293dd01660054a1080fb09da49940ae4083800e002400680a31b9203546a280e1002a1a64296803d1f4207ac0f88cf10322028435e8283051e0a54041800081c30024070800d01aa35149cb80a31f4214cca0e81ad1dca240a070c009000e4e5c00680d50146372429786ad1f42507410181ad0c4e06ec11780ab1c49035607b9421002a480c05793dc8147002407080d50de214b4036801d0a5e028c22b40d581c20354016806c81ab0024003805101aa0004141827b1c4a381c3268e270c22190206ac007284a3614a0f81d31c22448c07093ad225e36d407a81b901aa23dc6ef40d586820bfc78884130eda3a2c229850b028102de00a8ccb02f502760048007255d026e58a800880570274541800d025a026c01582af1285026e04e802b01360024001800d149a2a140038aaf1aee251a04dc00d025a026c00486f111da0344495409b8012001c04e802b155e07a43c3810d016e1aec00681270a160354540862d0156026a06aca7f027e2792026d0571d02114c00e84231ce601340d140b7800e002400681270de2142c68c92a108b2028e312810e813b001c0048377013a003409386f1120a3b94015850b155e24fc0358a44813b00ac285853280d7001c0f4810d1a324a8422c402b800e0024557802b00d62cb44538a7b0c4e1a6c772837703763aac5998b4f165e07b474f83b3063a47844fe8aff06ce0d7c0cb40818012001c2968a9c80d70024003802b155e00340358a7f12420ddc2968b3303da001c0938989153901ae0038009005614b408e820d00d602041bb8a828103001c00486270a5a083408e800d024e37341668d190156043404481bb042101ae0048627121a20d41bb81bb1b9a02ac4a0402b92862cd40038009155e01ac0068a410f0e3b0c59787850d2a00aa035c00700122abc03583b70a5a2ccc03fc0ed022901ae024800700122ccc34c8aaf03d200343138b3f0dd603b476c908507661fac3c28ec313b6091490d94230ce60b9a024c52d001100ae375800312e22cca008c3770011001e004837f001201fc379802b000e3cec31381b700220204024896316c601ac4e6408180121bcc01580071e76189c0768b6480930024024862d00221bcc01580071e76) (q (ReplayFast.packedGroup 6 0x4043801500e20b74006801500361b340388c591da2532c014800f01fa437c22c8c53191e324c09986cf008100a600a80712891006e038802d0036005404d401b805a000400d8029001a03b40968b331526256c01e81008053003400784cd005205bc0b980a912c900e60708c3908a9006e0168071000214cc0708065003603d485b8c31037a0e3c04c4029805200fc07d402d80e20004016850b16de03b4a24800e805b25a401c8d4700022dbc5a680ed002a00b459a408b802a0e8c045408d96de1334076800e811701c4000800d0ada036c04b8193030e125c79894c706ba3b447d98ed704de061414c408781c6116201cc001010e030c0308039001a0054051807300ae03b4088800f099a022c093808182360202045c1690271021e2858071013600e2038cb23019a060402586c1000203a4038801501de0054066818100961b04045801525ae021c03680eb188e02bc82b4087819a060402592d70d861b040588ef10a0e050c0ba407181d203340c0804b0002003404384bb00e206ac04980b1011a3bc4768816302eb05d40754093897603340c0804b001a024ca63940b235e496476880eb04d205d2049c4bb019a060402587731f42024c075806f05c6145c0f0829a81d7060400682a10546099412a4071819a060402586c30d82025c6b2935f083601c47378184810f03a400080cd0302012c360800d001e064c000800f056603a4066818100961b0c360800d01d605bc04382a1054609945ad40eb81d601ba074c13b01da00040c080cd00961b040da800d120603a20dac00f001a047a0d5c0010a65064e0b780da827700045b240db812e310c10480da81d3003403181270236346203ac13b00e902862668371001d01e60d58b6e80030284000804900060b7422c81330326321a000c00d02be066c0938049000604a40748d03000201e462440019f42001414782950506349469a8fdf000104a64728089076e04a409640a182be02820d5c62d16d506a60f880a2804306840104107817a50ea082c107020a04d20d3c0ed1221068e07680a6834315c42be8b6e80b7019c11d805a8323019c351411d82e61102003c0070239048e0038122824b001c0c84009800e0492001c0030011067e0fb8008817702ec004419b988200220cbd3330011063e0ed8008831b001c7d44187800e4eb20c2c0070bd905f6003821f001101460038051001105ee0df800882f33e140044175800e06aa021c043001105ce5168008805f0024003802e82df001c1ac41699e3200220b3c9a1001105963bd800882c7001c6e5415d98ee00220aac00713e5051e0dd80088283001c7284139800e27c2099c0070bb504a600383f28237001c2fd4115800e4a82089d0bf0011043e0038168821b2414004410ba41e0022081d331001103ee94c800881f34b0c00440f7a43a002207ad2670011039e755800881c7001c89140e18dd6002206cc6f10011035e35a800881ab1a6c00440cf8d320022066c6970011032e34a80088193001c56340c5800e29b2061c0071565028e0038aae8123001c5554073800e2afa037c0070615018e003820c80c3001c48c4057800e28c202ac6210011013e35d800880971af40044039800e2b2a019c6b9001100b6064908480432d342b98b46803b003c00e8d3b0096356c010827f051634b469382151f42001401c80ab28f90086004801d1a76313406780570066012c0108d5b002a003c1bb80370a4214646a88d051ab23bfca6381cb005a013c9838775000a3574169920a809705f400440338066003c13f8d2d0516349c10a801d1a760a5c6ad8fa1000a19346ae803928fa17cc62940398072548a019c009003a34ec0078c4d0d76356c01b8d510832153c06a401d8012003c149801d0a5a14bc1488c4d1ab6028c01b8e811aa21064787401d800e002400782931ab63b3413c8d2d050a349c10a829106ee018438787310e02449c6ae801d0a1612dc2908d050c26353466e809106c2343c0ec86d9267e0e3c012cc310a2e061a00ec009000e003c13c8d2d050a349c030870f0e02015410a829106ee00740a6814b18ae3c340dc80251ab2353403782db0942097435a80a3018a35542f99290803b0024003800f04f234b41428d270526356c030870f0e02449c6ae821505220ddc68286131a9a3dd400e809101ce01ca00ec009001e01843878d0504f234b41428d27042a1c043098d4d0d721ad41488c4d0066356400e80631a1e0e441c78d312a2617cc02540639a0a35640e587430e6203d41b082c502ca15c4209946108b5007600480070396003c13c8d2d050a349c10a80610e1e1c043098d4d0e860ddc99f818503b2007468740618012001c02a800f052231341428d2700660a4c6ad837702ce018c0658d51002a415c05e9123029a024202ac007001e0a4c6ad8ecd04f234b41428d27042a0a4462680c3019a347c02a9123275a01cc8978d051a9a343c0308f4e8197001c00782791a5a0a1469382150522313401982931ab6059c03185331aa2148428584191a0a02440739123275a01cc89784551a9a343c2f982db2a31028e0048c4d001e1aec0518d3b1ab61ad401b8d5126864d8c30880d48043002400783771a76356c0658d2d004203563268d5c819700246ad8c4d006e354420c86991d9a095c14e9307047617940d940a38146) (ReplayFast.packedGroup 6 0x1c0768ed880770384618803a807f002400185190a6500560048015000614cc0108fa1006201440708c31031e032c09a803b0a2a097c07a8cbf0722513c0cb403b8012003406581952841005600480030a66008401686751f4200c428c801500320b0ca5380338a32038461c816a8043038461c85170a3230c40de801902d6011c04c4019871e03d200ac0e1186206f428c838d01e9002600a80270052003401d8009017a093c22986c927765342004c009006600648d38021019a00a49e080270ad2060c3bb8015001a00ec6e19057017202cc0579245235e071406f401980660084066800900520054020850920ae106405c801926c610fc92281c48033002401980410a12005482b80b3235e00ec82a80b723d63a0401f815f003234040a4943b0086046c0844043806600ec014815f00320dc40d3890701e630ca020c0270042140c8f886c929a100fe0af803b001a13342b4811e806700842838033074647c450c4033804e14140ad402182be008400a82dc804300240148027002a00fc006803303e6026ca248e812686314c86f8459064a0c7402380bd0266096ca1d839302ee15aca288069044250a401081611bfa380c67f8ca705aa086201fc01521be506403b401980760272004c02702be00243ea8062801313f4006803b023e00ec01f801500fa00a4336815f0032335c27e84e709fe19d474081c9020e002201fc0290cda3e842808cc109fa00540068001025e077a00cc66d0cea005404d8019039100ee013822c80730c3c40f8821104a1e143c787a5065a4fbc1a2400184fe0002019c0d7000100c61488000805b0a2c0004029809e0002013c0330001006e0c0801b00c6063408a85c5009216f4026401b804e00a400d8b228053000401981ae804f286400dc0010066006c0af80490047010c64181788037018c09f8220803318d425a80fa80230044000400b81f612b40b34001803200540008019002a008c05c84528003002c00180e10002003408981188033002c001853301c230e428c8019021603ec227863c8033002c07380390bfa146407d400f8b3612b407d400b801e000400580d902262862007c00f00160364000810d003201242b28a3280330034005800102be049c06c8113021a01244998091135601ac51e400f801603640008113035e2c8a005c00f0016000413581812986330c00c8d0d202605c431f40198002002c135810d0d860604007829f2986006400d835b22522bca00cc001001a02d40a280188037000406a8363044a14840ee400f8016003c0138001001a1ab400d81811f42000405d8d6702c5003e0058027001e53240728a5109aa02e4014811b001a0ff2014c001001a006e00a8118801f002c0078027001a006c00a812701da029c04040278002175402a922901fe17a413a8199037a00a43568e6a8037000400686ad0033051c08c400b804e006c2908001084a4fb41148455017202cc005806d235e0a0c00c812b0bbd002e00d84251cbe115407191250a32002c01640278036145c07c80008017006c0188e5f002a003493280270046148402e800b099a31640c889648063006c290800d001e03f40188d8300760dc48af815301c601146a1403b803642dc00794cd002a003409381a31a8500c600d800f01e6146429080151f6e168c05c80bf0166038c01f8371007600c403380ed12b500c60068e291c5a37346c48d491f7616b401881771fb900ee000805d002a00340a793051da200ec0298f4b027a01bc151403f80ba003462c803b024100b68cc80791925006e00d80671d79007e89a81a88037000406a800d063e046400b801f00463a0a004c04701b9000600080090296053401380bd08a5002629080018012019c01f815d0baa17a436080cd005a006c28580e70002332c7409057089a02e4a1a810501ba068429981311c5100fe01f8009005a091400d850b00ce096c22c80af054100fe00d850b05b900b6004806724524b3c016401b8012006c0618041245200fa020c009048a006c0aa4029802a031a00dc00900ce006c2ea85e9245203340008029002a1cbc098850726c602846c48d4904ea05fa014c01b000214cc004806702ba1754914823b01fe1b040668001018e320c6c881b28037002400d8b4f007e08c4122802913d600340d8812c8053002403380e7143d006e004806701ce000400d8029151601045a4405f8fd6012e986865521090106004806701ce000405580ed001e4b3c159812304de384a014c00900ce039c0008015019e016c025808d0d821b0c6418d9103220064014804100be3904669860280bf0a84057845480833e848c5403f8012019c00a805b005b17c492c837904de02c48d740298012019c122831b06f1006e00480670c5a02ac0bd4009801201840008071005200244b1801b121e0edc74f893311e6022c08d40098002010454980410002006c014800900e200b401f80a5152d00b601681f10082006c014800900e2003404480750b621fa4724923d00af2a040888a2a808300b401480010012006c038800d0d1e0edc09d81f1219601d4481803e805b000403980090146000400d802900e200b4088803f014a017a01fc00d0ade01d403181270152045c90a402d801a015a014c0010a66002600d86cd00e2000400680150052243c004894d034a256a014c01500e2)))) (q (q (ReplayFast.packedGroup 4 0x400380050882038461893fe800f002400185330a320064003400580120004001853301c2001461c8519157a106477f80f501f6184463892bb002e0f6417c40058012000c29980c1000a000402d843d190600240068127000614cc07080cb0a2e1464618803303663b344148094800f038401240058012000c2998001000a023c00393cb001615b47e3400b8012032c0008005000614cc047811d01c250a4215800b234a1f1450b88f512e20552005c0091405001e004802f015a0004070801b000605940a080510856004400680cb02e6110475393090f260a74118824503860c3400391a50f961e2c19589e0800f0024581400581c20624004807b0002000c07080cb08820884a14819f243609140ce867307220b9a000c00301c2000426681890012000c2998001001e1354072817d001a049c002803f000e240c08d8c45006e3482003d1f1001500160048001000614cc0079039001200340938005120603dc47340059aa6194c69b400180120034001803f01ea0ecc29980211f42014400a803b035a001c0088001005a00c4020812d014e0074002804301e234bc6948aa11a7d010e0d688fd1b5e0c3c4cb404180120034001803f01ea0ecc29980211f42014400a803b035a00b4076801d19b6049476c85f10235001e00480a31666) (ReplayFast.packedGroup 3 0x4b4005800500220312005c0050016003c00b8005002227b200bc005002203640688a76802b00240cd802a801f004454a400b800a001e0048011000e1e7c0c58a82800f00240088007010629fa003c18b00bd0016004800501460c3c6d7842b02aa03dc06440059d9e1e143cf87831c9223540048001000a001c76787850f3e1e243f28b2f0092012c599400780123b3c3c487c90e7e1e0c3c68137068a4bf40ac89b9003e0e940818b32800b3b3c3c487c90f0a1e7c3f287831c920c3c89a8daf00020014024800711aa2dba003c1f1006a4212002c027000223545888b4d08f6282a001d1971a41000600480030a66)) (q (ReplayFast.packedGroup 2 0x5401c9261068a034c3c787af0f420f94326864f0025003e0048005025a044405180070016012474f83e70f421e3c00780090222028c02b94d7169d003e004804901b2001409681110046240c0428a008017002403f803c800f002409680050222028c0008129076e066c00481110146001c01e4005801a) (q (ReplayFast.packedGroup 1 0x257c49b816d024e018c7a1810f0005001e0008058800b2594000c00d00220024002812d0222000459f8009000e04b400281110146002c007815102ae) (ReplayFast.packedGroup 0 0xa400088f5000a000c00080d9013d000e00088f5000a001c000800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30922 : (runProg 6 (evenMask 217) (s30922,get4 s30922 0) p30922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h93 h99 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z798,(R (R Z5271 u22 22) u50 50),Z798,Z798⟩,⟨Z1649,(R Z6494 u28 28),Z1649,Z1649⟩,⟨(R u99 Z2647 99),Z7659,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z247,Z4331,Z247,Z247⟩,⟨(R u84 Z1005 84),Z5468,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1955,(R Z6829 u28 28),Z1955,Z1955⟩,Z3018⟩,⟨⟨(R u65 Z427 65),(R Z4791 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R Z5709 u38 38),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2166 108),Z7042,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3324⟩,⟨⟨(R Z673 u30 30),Z4937,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1443 u76 76),(R (R Z5871 u53 53) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2423,(R Z7248 u28 28),Z2423,Z2423⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6626,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2694,(R Z7758 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1021 84),(R (R Z5505 u53 53) u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1992 7),Z6873,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3057 121)⟩,⟨⟨Z486,(R (R Z4839 u76 76) u100 100),Z486,Z486⟩,⟨(R u121 Z1277 121),(R Z5737 u38 38),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z7080,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3378⟩,⟨⟨Z690,(R (R Z4987 u53 53) u117 117),Z690,Z690⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6034,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2449,Z7321,Z2449,Z2449⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4059,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),Z5373,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1759 u100 100),Z6731,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2876 u120 120)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4671,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1124 u118 118),Z5633,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u56 Z2047 56),Z6896,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3202 126)⟩,⟨⟨Z519,(R Z4863 u76 76),Z519,Z519⟩,⟨Z1358,Z5789,Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7128 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3439⟩,⟨⟨(R u7 Z714 7),Z5029,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1579 u29 29),Z6182,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2490,Z7418,Z2490,Z2490⟩,Z3696⟩⟩,⟨⟨⟨Z159,(R Z4219 u22 22),Z159,Z159⟩,⟨Z943,(R Z5406 u50 50),Z943,Z943⟩,⟨Z1834,Z6765,Z1834,Z1834⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4747 u53 53) u76 76) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),(R Z5673 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z6938,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z620 u29 29),(R Z4888 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1387,(R (R Z5834 u53 53) u117 117),Z1387,Z1387⟩,⟨(R u126 Z2384 126),Z7172,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z6358,Z1606,Z1606⟩,⟨Z2589,(R Z7530 u28 28),Z2589,Z2589⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u76 76),(R (R (R Z5281 u22 22) u53 53) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1654,Z6526,Z1654,Z1654⟩,⟨Z2652,(R Z7695 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4356 u53 53) u117 117),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1009 84),Z5476,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1963,(R Z6840 u28 28),Z1963,Z1963⟩,(R u57 Z3022 57)⟩,⟨⟨Z436,(R Z4797 u76 76),Z436,Z436⟩,⟨(R u84 Z1225 84),(R Z5718 u38 38),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2187,Z7053,Z2187,Z2187⟩,Z3335⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4946 u50 50),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1479 93),Z5970,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2428,(R Z7255 u28 28),Z2428,Z2428⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3976 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z5319,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z6686,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7766 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4559,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1051 93),(R Z5597 u100 100),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6883,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3071⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1296,(R (R (R Z5749 u38 38) u53 53) u117 117),Z1296,Z1296⟩,⟨(R u108 Z2269 108),Z7093,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3385⟩,⟨⟨Z695,(R Z5005 u38 38),Z695,Z695⟩,⟨(R u126 Z1541 126),Z6094,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2453,Z7332,Z2453,Z2453⟩,Z3621⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R (R Z5378 u53 53) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1764 u100 100),(R Z6738 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨(R u7 Z337 7),(R (R Z4713 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u118 118),(R Z5641 u50 50),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2058,Z6911,Z2058,Z2058⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4868 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1369,Z5801,Z1369,Z1369⟩,⟨Z2325,(R Z7135 u28 28),Z2325,Z2325⟩,Z3446⟩,⟨⟨(R u7 Z722 7),Z5037,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1583 93),Z6214,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2497 108),(R Z7448 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3713⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4239 u22 22) u53 53) u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z950 84),(R (R Z5414 u53 53) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1893 u38 38),(R Z6769 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z4771 u22 22) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5683 u53 53) u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z6965,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3263 u125 125)⟩,⟨⟨Z629,(R (R Z4893 u50 50) u76 76),Z629,Z629⟩,⟨Z1391,(R Z5842 u50 50),Z1391,Z1391⟩,⟨(R u126 Z2391 126),(R Z7192 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500⟩,⟨⟨Z770,(R (R Z5216 u22 22) u50 50),Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6390,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u118 118),Z7587,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u76 76),(R Z5287 u22 22),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1658,(R Z6550 u28 28),Z1658,Z1658⟩,⟨(R u99 Z2658 99),(R Z7736 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z290,Z4443,Z290,Z290⟩,⟨(R u84 Z1013 84),(R (R Z5484 u53 53) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1973 u118 118),(R Z6846 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3032 57)⟩,⟨⟨Z456,(R (R (R Z4809 u53 53) u76 76) u117 117),Z456,Z456⟩,⟨(R u57 Z1244 57),(R Z5724 u38 38),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2213 u35 35) u44 44),Z7066,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3352⟩,⟨⟨Z681,Z4951,Z681,Z681⟩,⟨(R u93 Z1487 93),(R Z5990 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z7278,Z2435,Z2435⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4007 u38 38) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5346 u50 50),Z864,Z864⟩,⟨(R (R Z1738 u38 38) u50 50),Z6714,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u56 Z2834 56),Z7806,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4595,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5617,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z6887,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z497,(R (R Z4852 u38 38) u76 76),Z497,Z497⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5764 u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7113,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3422⟩,⟨⟨Z701,(R Z5015 u50 50),Z701,Z701⟩,⟨(R u126 Z1546 126),Z6126,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7351,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R (R Z5386 u53 53) u117 117),Z909,Z909⟩,⟨(R u99 Z1808 99),Z6750,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨(R u7 Z341 7),(R (R Z4734 u22 22) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z5649 u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6920,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z547,(R Z4876 u76 76),Z547,Z547⟩,⟨Z1374,(R (R Z5812 u53 53) u117 117),Z1374,Z1374⟩,⟨(R Z2342 u125 125),Z7147,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3452⟩,⟨⟨(R u71 Z736 71),(R Z5045 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1590 93),Z6294,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2504,Z7459,Z2504,Z2504⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4271 u38 38),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R Z5454 u38 38),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z6782,Z1899,Z1899⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4777 u22 22) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,(R Z6996 u28 28),Z2131,Z2131⟩,(R u126 Z3302 126)⟩,⟨⟨(R u93 Z641 93),(R Z4921 u22 22),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1422 84),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2402,Z7216,Z2402,Z2402⟩,Z3517⟩,⟨⟨Z777,(R (R Z5241 u22 22) u50 50),Z777,Z777⟩,⟨Z1637,(R Z6410 u28 28),Z1637,Z1637⟩,⟨(R Z2612 u118 118),(R Z7592 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6594,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u56 Z2671 56),(R Z7745 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z294,(R (R (R Z4499 u53 53) u100 100) u117 117),Z294,Z294⟩,⟨(R u84 Z1017 84),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1977,Z6860,Z1977,Z1977⟩,(R u121 Z3047 121)⟩,⟨⟨Z476,(R (R Z4832 u50 50) u76 76),Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5730 u38 38),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z7072 u28 28),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,Z3372⟩,⟨⟨Z685,(R (R Z4962 u53 53) u117 117),Z685,Z685⟩,⟨(R (R u93 Z1497 93) u125 125),Z6018,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2440,Z7292,Z2440,Z2440⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4019 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5359 u53 53) u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,Z6720,Z1755,Z1755⟩,⟨(R (R Z2872 u117 117) u120 120),Z7835,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4647,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1113,(R Z5626 u50 50),Z1113,Z1113⟩,⟨(R u71 Z2023 71),(R Z6891 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3116 108)⟩,⟨⟨Z509,(R (R Z4858 u38 38) u76 76),Z509,Z509⟩,⟨Z1337,(R Z5778 u50 50),Z1337,Z1337⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7122,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3428⟩,⟨⟨Z705,Z5020,Z705,Z705⟩,⟨Z1562,Z6158,Z1562,Z1562⟩,⟨(R u108 Z2485 108),Z7375,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4191 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z5397 u50 50),Z935,Z935⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R Z6754 u28 28),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4741 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6926,Z2083,Z2083⟩,Z3246⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4882 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1378,(R Z5826 u50 50),Z1378,Z1378⟩,⟨(R Z2347 u125 125),Z7164,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩,⟨⟨(R u71 Z745 71),(R (R Z5053 u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1595 93),Z6330,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2542 121),(R Z7491 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4283,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5462 u38 38),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1921 u117 117),Z6791,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4783 u22 22) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1191 56),(R (R (R Z5703 u53 53) u100 100) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7022,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3317⟩,⟨⟨Z653,(R Z4929 u22 22),Z653,Z653⟩,⟨(R u84 Z1431 84),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2411,Z7227,Z2411,Z2411⟩,Z3545⟩,⟨⟨Z783,(R (R Z5256 u22 22) u100 100),Z783,Z783⟩,⟨Z1641,Z6442,Z1641,Z1641⟩,⟨(R u99 Z2642 99),Z7611,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,(R (R (R Z5273 u22 22) u53 53) u117 117),Z799,Z799⟩,⟨Z1651,Z6502,Z1651,Z1651⟩,⟨Z2648,Z7685,Z2648,Z2648⟩⟩,⟨⟨(R Z268 u22 22),Z4335,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1006 84),(R (R Z5469 u53 53) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1957,Z6831,Z1957,Z1957⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4793 u50 50) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2173 108),(R Z7043 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3325⟩,⟨⟨(R Z674 u46 46),Z4939,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1474 93),Z5954,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2425,(R Z7249 u28 28),Z2425,Z2425⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6666,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u84 Z2696 84),(R Z7760 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4551 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1022 84),(R (R Z5587 u38 38) u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1993 7),Z6875,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z487 u76 76),(R (R Z4841 u76 76) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u99 Z2226 99),Z7081,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3380⟩,⟨⟨Z691,(R Z4992 u100 100),Z691,Z691⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6046,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2450,(R Z7322 u28 28),Z2450,Z2450⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z5374,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1760 u100 100),Z6732,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2877 u117 117)⟩,⟨⟨Z334,(R (R (R Z4679 u50 50) u53 53) u117 117),Z334,Z334⟩,⟨(R Z1125 u118 118),(R (R Z5634 u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2048,Z6898,Z2048,Z2048⟩,(R u126 Z3203 126)⟩,⟨⟨Z535,(R (R (R Z4864 u53 53) u76 76) u117 117),Z535,Z535⟩,⟨(R Z1363 u28 28),(R Z5790 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7129 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R Z5030 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1580 93),Z6190,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2491 108),Z7421,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3707⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4224 u22 22),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),(R Z5407 u50 50),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1837,Z6766,Z1837,Z1837⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z366 71),(R Z4749 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5676 u53 53) u100 100) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6940,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3259 u125 125)⟩,⟨⟨Z621,(R (R Z4889 u50 50) u76 76),Z621,Z621⟩,⟨Z1388,(R Z5838 u50 50),Z1388,Z1388⟩,⟨(R u126 Z2386 126),Z7177,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩,⟨⟨Z754,(R Z5207 u22 22),Z754,Z754⟩,⟨Z1614,(R Z6362 u28 28),Z1614,Z1614⟩,⟨Z2590,Z7545,Z2590,Z2590⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z806 u76 76),(R Z5284 u22 22),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1655,Z6530,Z1655,Z1655⟩,⟨(R u99 Z2655 99),(R Z7696 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z287,Z4431,Z287,Z287⟩,⟨(R u84 Z1010 84),Z5480,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1965,(R Z6842 u28 28),Z1965,Z1965⟩,(R u57 Z3029 57)⟩,⟨⟨Z440,(R Z4798 u76 76),Z440,Z440⟩,⟨(R Z1232 u120 120),(R (R Z5719 u38 38) u50 50),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2189,(R Z7058 u28 28),Z2189,Z2189⟩,Z3337⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4947,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1481 93),Z5974,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2429,(R Z7256 u28 28),Z2429,Z2429⟩,Z3570⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z3983 u22 22) u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z854 65),Z5322,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z6702,Z1712,Z1712⟩,⟨Z2825,(R Z7767 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4575 u53 53) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1054 93),(R (R Z5602 u38 38) u50 50),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),Z6884,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z491,(R (R Z4849 u38 38) u76 76),Z491,Z491⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5753,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2271 108),(R Z7097 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3386⟩,⟨⟨Z696,(R (R Z5006 u38 38) u50 50),Z696,Z696⟩,⟨(R u126 Z1542 126),Z6098,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,Z7338,Z2454,Z2454⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),Z5380,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1802 99),Z6740,(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z338 7),(R (R Z4715 u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R Z5642 u50 50),Z1129,Z1129⟩,⟨Z2071,Z6912,Z2071,Z2071⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4869 u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1370,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1370,Z1370⟩,⟨Z2332,(R Z7136 u28 28),Z2332,Z2332⟩,Z3447⟩,⟨⟨(R u7 Z723 7),(R (R Z5038 u53 53) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1586,Z6222,Z1586,Z1586⟩,⟨(R u108 Z2498 108),(R Z7450 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3715⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z952 84),Z5435,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6771,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4773 u22 22) u38 38) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5686 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z6976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4894 u53 53) u76 76) u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1392,(R (R Z5843 u53 53) u117 117),Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z7194,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3501⟩,⟨⟨Z771,(R Z5217 u22 22),Z771,Z771⟩,⟨Z1633,Z6394,Z1633,Z1633⟩,⟨(R Z2608 u118 118),(R Z7588 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R (R Z5288 u22 22) u53 53) u117 117),Z811,Z811⟩,⟨Z1659,(R Z6558 u28 28),Z1659,Z1659⟩,⟨(R u99 Z2659 99),(R Z7739 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z291,(R (R Z4455 u53 53) u117 117),Z291,Z291⟩,⟨(R u84 Z1014 84),(R Z5488 u50 50),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1974 u118 118),(R Z6847 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨Z459,(R (R Z4826 u76 76) u100 100),Z459,Z459⟩,⟨(R u57 Z1245 57),(R Z5725 u38 38),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2214 u35 35) u44 44),Z7068,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3353⟩,⟨⟨Z682,Z4956,Z682,Z682⟩,⟨(R u93 Z1490 93),Z5998,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2437,Z7284,Z2437,Z2437⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4011 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5348 u53 53) u117 117),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1743,Z6715,Z1743,Z1743⟩,⟨(R Z2851 u53 53),Z7809,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z322 71),Z4619,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R (R Z5621 u53 53) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u108 Z3105 108)⟩,⟨⟨Z499,(R (R (R Z4853 u38 38) u50 50) u76 76),Z499,Z499⟩,⟨Z1322,(R (R Z5770 u53 53) u117 117),Z1322,Z1322⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7116,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3424⟩,⟨⟨Z702,Z5016,Z702,Z702⟩,⟨Z1553,(R Z6130 u28 28),Z1553,Z1553⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7354 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4107 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z910,(R Z5391 u50 50),Z910,Z910⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z6751,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R u7 Z342 7),(R Z4736 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R Z5653 u38 38) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u120 120),Z6921,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z548,(R (R Z4877 u50 50) u76 76),Z548,Z548⟩,⟨Z1375,(R Z5817 u50 50),Z1375,Z1375⟩,⟨(R Z2344 u125 125),Z7150,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3454⟩,⟨⟨(R u71 Z739 71),(R Z5046 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1591 93),Z6298,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2507,Z7474,Z2507,Z2507⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4275,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R Z5456 u38 38),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R Z6783 u28 28),Z1902,Z1902⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5696 u50 50) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z6999 u28 28),Z2136,Z2136⟩,(R u126 Z3303 126)⟩,⟨⟨(R u93 Z644 93),(R Z4924 u22 22),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1425 84),(R Z5855 u50 50),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2404,(R Z7217 u28 28),Z2404,Z2404⟩,Z3519⟩,⟨⟨Z779,(R (R (R Z5243 u22 22) u53 53) u117 117),Z779,Z779⟩,⟨Z1638,Z6418,Z1638,Z1638⟩,⟨Z2613,(R Z7594 u28 28),Z2613,Z2613⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),(R (R Z5301 u22 22) u50 50),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z6610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2672 56),(R Z7746 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z295,(R Z4515 u38 38),Z295,Z295⟩,⟨(R u84 Z1018 84),(R Z5498 u50 50),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1981 7),Z6862,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z483,(R Z4833 u76 76),Z483,Z483⟩,⟨(R u121 Z1271 121),(R (R Z5732 u38 38) u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2221 108),Z7074,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3373⟩,⟨⟨Z686,Z4981,Z686,Z686⟩,⟨(R (R u93 Z1498 93) u125 125),Z6022,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2444,(R Z7297 u28 28),Z2444,Z2444⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4023 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R Z5365 u38 38),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,Z6726,Z1756,Z1756⟩,⟨(R (R Z2873 u117 117) u120 120),Z7846,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4652 u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,(R (R Z5628 u53 53) u117 117),Z1114,Z1114⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,(R u108 Z3117 108)⟩,⟨⟨Z514,(R Z4860 u76 76),Z514,Z514⟩,⟨Z1339,(R (R Z5779 u53 53) u117 117),Z1339,Z1339⟩,⟨Z2295,Z7123,Z2295,Z2295⟩,Z3430⟩,⟨⟨(R u7 Z707 7),Z5021,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1563,Z6162,Z1563,Z1563⟩,⟨(R u108 Z2486 108),Z7390,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4195 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z5399 u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6759,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z362 71),(R Z4744 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R (R Z5661 u38 38) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6927,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3254⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4883 u50 50) u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1379,(R Z5827 u50 50),Z1379,Z1379⟩,⟨(R u126 Z2377 126),Z7165,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3470⟩,⟨⟨(R u71 Z746 71),(R Z5198 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1597,Z6338,Z1597,Z1597⟩,⟨(R u121 Z2547 121),Z7500,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4297 u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),Z5464,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1923 u117 117),Z6805,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z421 65),(R Z4784 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5704 u53 53) u100 100) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7024,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3320⟩,⟨⟨Z654,(R Z4930 u22 22),Z654,Z654⟩,⟨Z1433,(R Z5862 u50 50),Z1433,Z1433⟩,⟨Z2412,Z7242,Z2412,Z2412⟩,Z3546⟩,⟨⟨Z787,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z787,Z787⟩,⟨Z1642,Z6446,Z1642,Z1642⟩,⟨Z2643,Z7622,Z2643,Z2643⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,(R Z5276 u22 22),Z800,Z800⟩,⟨Z1652,Z6514,Z1652,Z1652⟩,⟨(R u99 Z2649 99),(R Z7689 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R Z269 u38 38),Z4339,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1007 84),Z5472,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1959,Z6838,Z1959,Z1959⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),(R Z4794 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),(R Z5716 u38 38),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2175 108),Z7048,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3326⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4940 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1475 93),Z5958,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2426,(R Z7252 u28 28),Z2426,Z2426⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5312 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6670,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u84 Z2701 84),(R Z7761 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z312 7),Z4555,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5594 u53 53) u100 100) u117 117),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u7 Z1997 7),Z6876,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z4842 u76 76) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u99 Z2230 99),(R Z7085 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3382⟩,⟨⟨Z692,(R Z4995 u100 100),Z692,Z692⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6062 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2451,Z7327,Z2451,Z2451⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4063,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),(R Z5376 u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1761 u100 100),Z6733,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u56 (R u54 Z2879 54) 56)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u118 118),(R Z5638 u50 50),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u56 Z2049 56),Z6899,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u126 Z3205 126)⟩,⟨⟨Z538,(R Z4866 u76 76),Z538,Z538⟩,⟨(R Z1364 u28 28),(R (R Z5792 u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7132 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3443⟩,⟨⟨(R u7 Z719 7),(R (R Z5032 u53 53) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1581 93),(R Z6194 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2493 108),(R Z7444 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3708⟩⟩,⟨⟨⟨Z163,(R Z4227 u22 22),Z163,Z163⟩,⟨(R u84 Z947 84),(R (R Z5408 u53 53) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1843 u35 35) u44 44),Z6767,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z367 71),(R Z4750 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5679 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6941,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3260 u125 125)⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1389,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1389,Z1389⟩,⟨(R u126 Z2388 126),Z7186,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3495⟩,⟨⟨Z758,(R Z5212 u22 22),Z758,Z758⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6370,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z7568 u28 28),Z2596,Z2596⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z807 u76 76),(R Z5285 u22 22),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1656,(R Z6534 u28 28),Z1656,Z1656⟩,⟨(R u99 Z2656 99),Z7732,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z288,Z4435,Z288,Z288⟩,⟨(R u84 Z1011 84),Z5481,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1968,(R Z6843 u28 28),Z1968,Z1968⟩,(R u57 Z3030 57)⟩,⟨⟨Z452,(R Z4803 u76 76),Z452,Z452⟩,⟨Z1235,(R (R (R Z5721 u38 38) u53 53) u117 117),Z1235,Z1235⟩,⟨(R (R Z2210 u35 35) u44 44),Z7060,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3339⟩,⟨⟨Z679,(R (R Z4948 u53 53) u117 117),Z679,Z679⟩,⟨(R u93 Z1484 93),Z5978,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2430,Z7267,Z2430,Z2430⟩,Z3572⟩⟩,⟨⟨⟨Z35,(R Z3988 u76 76),Z35,Z35⟩,⟨(R u65 Z856 65),(R (R Z5323 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1714,Z6710,Z1714,Z1714⟩,⟨(R u56 Z2830 56),(R Z7768 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z318 71),Z4587,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1060 93),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2013 71),Z6885,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z492 u76 76),(R (R Z4850 u38 38) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5755 u50 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2274 108),Z7102,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3388⟩,⟨⟨Z699,(R (R (R Z5008 u38 38) u53 53) u117 117),Z699,Z699⟩,⟨(R u126 Z1544 126),Z6114,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2463,Z7348,Z2463,Z2463⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5381,Z907,Z907⟩,⟨(R u99 Z1803 99),Z6743,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u7 Z339 7),(R (R Z4716 u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z5643 u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6915,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3211⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4870 u50 50) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1372,(R Z5806 u50 50),Z1372,Z1372⟩,⟨Z2334,Z7140,Z2334,Z2334⟩,Z3449⟩,⟨⟨(R u7 Z725 7),(R Z5042 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1588,Z6226,Z1588,Z1588⟩,⟨(R u108 Z2499 108),(R Z7451 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3716⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z4263,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z958,(R (R Z5439 u53 53) u117 117),Z958,Z958⟩,⟨(R (R Z1895 u38 38) u53 53),Z6774,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u121 Z2956 121)⟩,⟨⟨Z386,(R (R Z4774 u22 22) u76 76),Z386,Z386⟩,⟨(R u71 Z1171 71),(R Z5692 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z6987,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3293 126)⟩,⟨⟨Z632,(R (R (R Z4899 u53 53) u76 76) u117 117),Z632,Z632⟩,⟨Z1393,(R (R Z5848 u53 53) u117 117),Z1393,Z1393⟩,⟨(R u126 Z2394 126),Z7197,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3503⟩,⟨⟨Z774,(R (R (R Z5218 u22 22) u53 53) u117 117),Z774,Z774⟩,⟨Z1634,Z6398,Z1634,Z1634⟩,⟨Z2610,(R Z7589 u28 28),Z2610,Z2610⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5290 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R Z6562 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,(R Z7742 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z292,Z4467,Z292,Z292⟩,⟨(R u84 Z1015 84),(R (R Z5490 u53 53) u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1975 u118 118),Z6854,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3045 121)⟩,⟨⟨Z472,(R Z4828 u76 76),Z472,Z472⟩,⟨(R u121 Z1265 121),(R (R Z5726 u38 38) u50 50),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2216 108),Z7069,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3355⟩,⟨⟨Z683,Z4958,Z683,Z683⟩,⟨(R (R u93 Z1495 93) u125 125),Z6006,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2438,Z7285,Z2438,Z2438⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4012 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z5353 u100 100),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1744,Z6716,Z1744,Z1744⟩,⟨Z2868,Z7815,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z324 71),Z4623,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,Z5624,Z1108,Z1108⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6889,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u108 Z3107 108)⟩,⟨⟨Z500,(R (R Z4854 u38 38) u76 76),Z500,Z500⟩,⟨Z1328,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1328,Z1328⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7118 u28 28),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3425⟩,⟨⟨Z703,(R (R Z5017 u53 53) u117 117),Z703,Z703⟩,⟨Z1558,Z6138,Z1558,Z1558⟩,⟨(R u108 Z2481 108),(R Z7357 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z915,(R (R Z5393 u53 53) u117 117),Z915,Z915⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z6752,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R u7 Z343 7),(R Z4738 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6922 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z551,(R Z4878 u76 76),Z551,Z551⟩,⟨Z1376,(R (R Z5819 u53 53) u117 117),Z1376,Z1376⟩,⟨(R Z2345 u125 125),Z7158,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3456⟩,⟨⟨(R u71 Z740 71),(R (R Z5047 u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1592 93),Z6306,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2535 121),Z7480,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4276,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5458 u38 38) u50 50),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,Z6785,Z1919,Z1919⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R (R (R Z5698 u53 53) u100 100) u117 117),Z1177,Z1177⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7000 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3306 126)⟩,⟨⟨Z647,(R (R Z4926 u22 22) u38 38),Z647,Z647⟩,⟨Z1427,(R Z5856 u50 50),Z1427,Z1427⟩,⟨Z2407,Z7222,Z2407,Z2407⟩,Z3522⟩,⟨⟨Z780,(R (R (R Z5252 u22 22) u50 50) u100 100),Z780,Z780⟩,⟨Z1639,Z6430,Z1639,Z1639⟩,⟨Z2620,(R Z7595 u28 28),Z2620,Z2620⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z6618,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R Z7747 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z296,(R Z4523 u38 38),Z296,Z296⟩,⟨(R u84 Z1019 84),(R (R Z5499 u53 53) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1986 7),Z6869,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3055 121)⟩,⟨⟨Z484,(R (R (R Z4834 u53 53) u76 76) u117 117),Z484,Z484⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2222 108),Z7076,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3375⟩,⟨⟨Z687,(R Z4985 u50 50),Z687,Z687⟩,⟨(R (R u93 Z1499 93) u125 125),Z6026,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2446,Z7299,Z2446,Z2446⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4047 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,(R (R Z5367 u38 38) u50 50),Z897,Z897⟩,⟨Z1757,Z6728,Z1757,Z1757⟩,⟨(R (R Z2874 u117 117) u120 120),Z7848,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4659 u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1116,Z5631,Z1116,Z1116⟩,⟨(R u56 Z2036 56),Z6893,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3119⟩,⟨⟨Z515,(R Z4861 u76 76),Z515,Z515⟩,⟨Z1340,(R (R Z5784 u53 53) u117 117),Z1340,Z1340⟩,⟨Z2310,Z7125,Z2310,Z2310⟩,Z3433⟩,⟨⟨(R u7 Z710 7),(R Z5023 u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u29 29),Z6174,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u108 Z2487 108),Z7395,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3690⟩⟩,⟨⟨⟨Z141,(R Z4203 u22 22),Z141,Z141⟩,⟨(R Z940 u20 20),(R Z5403 u50 50),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1830,Z6762,Z1830,Z1830⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4745 u50 50) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5668 u53 53) u100 100) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6930,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3256⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4884 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1381,(R (R Z5828 u53 53) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2380 126),Z7166,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3471⟩,⟨⟨(R u71 Z748 71),(R Z5200 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1598,Z6342,Z1598,Z1598⟩,⟨(R u121 Z2548 121),Z7521,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4299 u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1003 84),Z5465,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1951,(R Z6808 u28 28),Z1951,Z1951⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z4787 u76 76) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),(R Z5707 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2163 108),Z7026,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3321⟩,⟨⟨Z657,(R (R Z4931 u22 22) u50 50),Z657,Z657⟩,⟨(R u84 Z1435 84),(R (R Z5864 u53 53) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2413,Z7243,Z2413,Z2413⟩,Z3547⟩,⟨⟨Z788,(R Z5268 u22 22),Z788,Z788⟩,⟨Z1644,(R Z6454 u28 28),Z1644,Z1644⟩,⟨(R u99 Z2645 99),Z7630,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,(R (R Z5279 u22 22) u50 50),Z804,Z804⟩,⟨Z1653,Z6522,Z1653,Z1653⟩,⟨(R u99 Z2651 99),(R Z7692 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4343,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1008 84),Z5473,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1961,(R Z6839 u28 28),Z1961,Z1961⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4795 u53 53) u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R Z5717 u38 38),Z1222,Z1222⟩,⟨(R u108 Z2177 108),Z7051,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3333⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4944,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1476 93),Z5962,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2427,(R Z7254 u28 28),Z2427,Z2427⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3975 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z5317,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z6682,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2707 84),(R Z7762 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z315 7),Z4556,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5596 u100 100),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u71 Z2007 71),Z6881,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4843 u50 50) u76 76) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1288,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1288,Z1288⟩,⟨(R u99 Z2233 99),Z7090,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3384⟩,⟨⟨Z693,(R (R (R Z4998 u53 53) u100 100) u117 117),Z693,Z693⟩,⟨(R u126 Z1539 126),Z6082,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2452,Z7330,Z2452,Z2452⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4079 u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z5377,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1762 u100 100),Z6737,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u56 (R u54 Z2881 54) 56)⟩,⟨⟨(R u7 Z336 7),(R (R Z4695 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2052 u38 38),Z6900,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4867 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1368,(R Z5796 u50 50),Z1368,Z1368⟩,⟨(R Z2321 u61 61),(R Z7134 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3445⟩,⟨⟨(R u7 Z720 7),(R Z5036 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1582 93),Z6202,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2495,(R Z7445 u28 28),Z2495,Z2495⟩,Z3710⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4228 u22 22),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z948 84),(R (R Z5413 u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1871,Z6768,Z1871,Z1871⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4768 u22 22) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5680 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z6961 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u93 Z628 93),(R (R Z4892 u50 50) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1390,(R Z5841 u50 50),Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z7191,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3498⟩,⟨⟨Z765,(R Z5214 u22 22),Z765,Z765⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6382,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R Z7578 u28 28),Z2602,Z2602⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z809 u76 76),(R (R Z5286 u22 22) u50 50),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1657,(R Z6538 u28 28),Z1657,Z1657⟩,⟨Z2657,(R Z7733 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z289,Z4439,Z289,Z289⟩,⟨(R u84 Z1012 84),(R Z5482 u50 50),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1971 u118 118),(R Z6845 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3031 57)⟩,⟨⟨Z453,(R (R Z4807 u50 50) u76 76),Z453,Z453⟩,⟨(R u57 Z1239 57),(R Z5723 u38 38),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u44 44),Z7063,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3351⟩,⟨⟨Z680,Z4950,Z680,Z680⟩,⟨(R u93 Z1485 93),Z5986,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2433,Z7270,Z2433,Z2433⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3999 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z5344,Z859,Z859⟩,⟨(R (R Z1735 u38 38) u50 50),Z6713,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 Z2833 56),Z7803,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4591,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1072 u117 117),(R (R Z5613 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6886,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z493,(R (R Z4851 u38 38) u76 76),Z493,Z493⟩,⟨(R (R Z1312 u28 28) u58 58),Z5760,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2280 108),Z7105,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3390⟩,⟨⟨Z700,Z5013,Z700,Z700⟩,⟨(R u126 Z1545 126),Z6118,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7350,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4091,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,Z5382,Z908,Z908⟩,⟨(R u99 Z1805 99),Z6746,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z340 7),(R (R Z4719 u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5648 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u100 100),Z6919,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3231⟩,⟨⟨(R Z545 u67 67),(R Z4875 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1373,(R (R Z5807 u53 53) u117 117),Z1373,Z1373⟩,⟨Z2336,Z7143,Z2336,Z2336⟩,Z3451⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,(R Z6254 u28 28),Z1589,Z1589⟩,⟨Z2500,(R Z7452 u28 28),Z2500,Z2500⟩,Z3718⟩⟩,⟨⟨⟨Z194,(R Z4267 u100 100),Z194,Z194⟩,⟨(R Z969 u67 67),(R (R (R Z5450 u53 53) u100 100) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1898,Z6777,Z1898,Z1898⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,(R (R Z4776 u22 22) u76 76),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5693 u50 50) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z6995 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u93 Z635 93),(R (R (R Z4900 u53 53) u76 76) u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1421,(R (R Z5849 u53 53) u117 117),Z1421,Z1421⟩,⟨Z2401,Z7200,Z2401,Z2401⟩,Z3505⟩,⟨⟨Z776,(R Z5240 u22 22),Z776,Z776⟩,⟨Z1635,Z6406,Z1635,Z1635⟩,⟨(R Z2611 u118 118),(R Z7591 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1680 u35 35),(R Z6566 u28 28),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2666,(R Z7743 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z293,(R Z4477 u100 100),Z293,Z293⟩,⟨(R u84 Z1016 84),(R Z5494 u50 50),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1976 u118 118),Z6857,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨Z473,(R Z4830 u76 76),Z473,Z473⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z7071,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,Z3357⟩,⟨⟨Z684,Z4959,Z684,Z684⟩,⟨(R (R u93 Z1496 93) u125 125),Z6010,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2439,Z7290,Z2439,Z2439⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4015 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z5358 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,Z6719,Z1746,Z1746⟩,⟨Z2869,Z7817,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4635 u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1110,Z5625,Z1110,Z1110⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6890,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u108 Z3114 108)⟩,⟨⟨Z503,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),Z503,Z503⟩,⟨Z1336,(R Z5777 u50 50),Z1336,Z1336⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7120,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3427⟩,⟨⟨Z704,Z5019,Z704,Z704⟩,⟨Z1560,Z6150,Z1560,Z1560⟩,⟨Z2484,Z7372,Z2484,Z2484⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4119,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z5395,Z917,Z917⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z6753,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,(R u56 Z2897 56)⟩,⟨⟨(R u7 Z344 7),(R (R Z4739 u76 76) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R Z5658 u38 38) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6924,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3243⟩,⟨⟨Z557,(R (R (R Z4879 u53 53) u76 76) u117 117),Z557,Z557⟩,⟨Z1377,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1377,Z1377⟩,⟨(R Z2346 u125 125),Z7161,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3458⟩,⟨⟨(R u71 Z742 71),(R (R Z5052 u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1594 93),(R Z6310 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2541 121),Z7481,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4279,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1000 84),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1920 u117 117),Z6788,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u65 Z415 65),(R (R Z4782 u22 22) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5701 u100 100),Z1182,Z1182⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7003,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R Z3315 u120 120)⟩,⟨⟨Z652,(R Z4927 u22 22),Z652,Z652⟩,⟨(R u84 Z1429 84),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2409,Z7225,Z2409,Z2409⟩,Z3524⟩,⟨⟨Z782,(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),Z782,Z782⟩,⟨Z1640,Z6438,Z1640,Z1640⟩,⟨(R Z2634 u35 35),(R Z7596 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z5306 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z6622,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2683 56),(R Z7754 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4527 u38 38),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1020 84),(R (R Z5504 u53 53) u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1987 7),Z6872,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3056 121)⟩,⟨⟨Z485,(R (R (R Z4838 u38 38) u76 76) u100 100),Z485,Z485⟩,⟨(R u121 Z1276 121),(R Z5736 u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z7077,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,Z3376⟩,⟨⟨Z689,Z4986,Z689,Z689⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6030,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2448,Z7302,Z2448,Z2448⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4055 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z899,(R (R (R Z5369 u38 38) u53 53) u117 117),Z899,Z899⟩,⟨Z1758,Z6730,Z1758,Z1758⟩,(R (R Z2875 u117 117) u120 120)⟩,⟨⟨(R u71 Z332 71),Z4667,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1119,(R Z5632 u50 50),Z1119,Z1119⟩,⟨(R u56 Z2038 56),Z6895,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u126 Z3200 126)⟩,⟨⟨Z518,(R (R Z4862 u50 50) u76 76),Z518,Z518⟩,⟨Z1341,(R (R Z5785 u53 53) u117 117),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z7126,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3437⟩,⟨⟨(R u7 Z713 7),(R (R Z5025 u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u29 29),Z6178,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2489,(R Z7413 u28 28),Z2489,Z2489⟩,Z3691⟩⟩,⟨⟨⟨Z156,(R Z4215 u22 22),Z156,Z156⟩,⟨(R Z942 u20 20),(R (R (R Z5404 u50 50) u53 53) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,Z6764,Z1831,Z1831⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z364 71),(R Z4746 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R Z5672 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z6936 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3257⟩,⟨⟨Z599,(R (R (R Z4885 u53 53) u76 76) u117 117),Z599,Z599⟩,⟨Z1384,(R (R Z5833 u53 53) u117 117),Z1384,Z1384⟩,⟨(R u126 Z2382 126),Z7170,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3472⟩,⟨⟨(R u71 Z749 71),(R (R Z5202 u22 22) u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1604,Z6350,Z1604,Z1604⟩,⟨(R Z2556 u117 117),(R Z7526 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4300 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5467 u50 50),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1954,Z6817,Z1954,Z1954⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z4788 u38 38) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R Z5708 u38 38),Z1210,Z1210⟩,⟨(R u108 Z2164 108),Z7034,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3323⟩,⟨⟨Z663,(R (R (R Z4933 u22 22) u53 53) u117 117),Z663,Z663⟩,⟨(R u84 Z1438 84),(R (R Z5865 u53 53) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2418,Z7245,Z2418,Z2418⟩,Z3548⟩,⟨⟨Z794,(R Z5269 u22 22),Z794,Z794⟩,⟨Z1646,Z6482,Z1646,Z1646⟩,⟨Z2646,Z7632,Z2646,Z2646⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30922 ok30922)
