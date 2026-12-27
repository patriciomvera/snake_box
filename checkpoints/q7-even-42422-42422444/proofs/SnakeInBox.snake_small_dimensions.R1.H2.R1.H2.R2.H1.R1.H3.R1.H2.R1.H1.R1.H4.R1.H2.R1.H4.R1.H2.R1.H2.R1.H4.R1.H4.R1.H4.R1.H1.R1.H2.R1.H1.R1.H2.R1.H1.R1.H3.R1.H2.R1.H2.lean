import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28735 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080976068271767563) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 8264952085320225423400) (lf 58827831877675) (lf 58827831877675)) (node (lf 1098997070630109380) (lf 136347495645256) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130791) (lf 7453160222693544607756) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 102266661453876) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550840499) (lf 8634031084182186917932) (lf 12550840499) (lf 12550840499)) (node (lf 696397) (lf 8855491114249139077204) (lf 696397) (lf 696397)) (node (lf 3178785) (lf 7305658332095684329492) (lf 3178785) (lf 3178785))) (node (node (lf 14362534034) (lf 116561923440716) (lf 14362534034) (lf 14362534034)) (node (lf 14161600707) (lf 8412724202890844700724) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012120989734) (lf 1130514567211335702) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3162443) (lf 7674611231267590848538) (lf 3162443) (lf 3162443))) (node (node (lf 55528357404707) (lf 8264952078723155656732) (lf 55528357404707) (lf 55528357404707)) (node (lf 128656552321218) (lf 1035953265466703926) (lf 128656552321218) (lf 128656552321218)) (node (lf 69826438324327) (lf 6493992579054663139336) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408255) (lf 8781442903887011250214) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 92365017120808) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441649815) (lf 8855392030659290234956) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 7674566187574735667212) (lf 2089087) (lf 2089087))) (node (node (lf 1140957193) (lf 589878) (lf 1140957193) (lf 1140957193)) (node (lf 3691405335) (lf 9371954890327439704108) (lf 3691405335) (lf 3691405335)) (node (lf 17114587351) (lf 9371972927815693402198) (lf 17114587351) (lf 17114587351)) (node (lf 3162411) (lf 7674737328758622568468) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236565) (lf 139652204838996) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943859833552900) (lf 963875879145439286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16711999717) (lf 1130517867088445482) (lf 16711999717) (lf 16711999717)) (node (lf 3178845) (lf 8191093047033168429088) (lf 3178845) (lf 3178845))) (node (node (lf 95119098552453) (lf 864776896402423836) (lf 95119098552453) (lf 95119098552453)) (node (lf 936861435992506508) (lf 1053944574500356154) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 202317723713584) (lf 6494019600652427411464) (lf 202317723713584) (lf 202317723713584)) (node (lf 15435874315) (lf 7231916403891613597738) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 13221568645) (lf 94569274638376) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 1008898681950912552) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287348809) (lf 9371954907919625748556) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 7674638245168773726220) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 117660227125306) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732654632) (lf 918833285130944564) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6913040483) (lf 1080990361923141722) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7453232285785140805654) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (node (lf 12027664485213765386246) (lf 112156226453558) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1630363545429098570) (lf 5534689829625983565832) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359083) (lf 6494001601647080685604) (lf 3359083) (lf 3359083))) (node (node (lf 88858040197222780681601030) (lf 8633995046589074866204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395977) (lf 1008911876090445888) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666396739890462770) (lf 8191237149027105013768) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 918828887084204043) (lf 7453367408067613327408) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 9740205152083120300038) (lf 139649252048936) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91882494649641645491191848) (lf 963864884029079596) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 136354476007638) (lf 1053958868151517268) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283283) (lf 126456722931776) (lf 117110136283283) (lf 117110136283283)) (node (lf 2080954) (lf 8634031088580233429044) (lf 2080954) (lf 2080954)) (node (lf 195719848542244) (lf 8855491120846208843872) (lf 195719848542244) (lf 195719848542244)) (node (lf 3440961) (lf 7674755344256643710998) (lf 3440961) (lf 3440961))) (node (node (lf 15033958561) (lf 136355146301546) (lf 15033958561) (lf 15033958561)) (node (lf 44535120437257) (lf 1080981565829988406) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177963) (lf 7969669054559328321544) (lf 16175177963) (lf 16175177963)) (node (lf 3391859) (lf 7453376408669798318116) (lf 3391859) (lf 3391859))) (node (node (lf 2751782921) (lf 1116978477548650524) (lf 2751782921) (lf 2751782921)) (node (lf 5704933443) (lf 116554273030216) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 5682263784414951669772) (lf 2040053) (lf 2040053)) (node (lf 112155286749195) (lf 8781541999571487998020) (lf 112155286749195) (lf 112155286749195))))) (node (node (node (node (lf 155659) (lf 1008923970718318603) (lf 155659) (lf 155659)) (node (lf 90068884532266470469812234) (lf 954855485616865320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1098997070629994644) (lf 1053965465221333064) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577781975) (lf 6125012663782550487052) (lf 16577781975) (lf 16577781975))) (node (node (lf 112160656171140) (lf 116560312827956) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550824083) (lf 963864884297777196) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 9372026969911710318676) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 7453250299084138692628) (lf 3293473) (lf 3293473))) (node (node (lf 50031738724379) (lf 125358016593996) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 9150593965840568942644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847527) (lf 1103492969715548186) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 7453376403172240179226) (lf 3178833) (lf 3178833))) (node (node (lf 55528894308389) (lf 954848888547098652) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 1144040757645852726) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538450182190) (lf 7674584199774221926408) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3539327) (lf 7969876236634862157862) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1409359877) (lf 10469572636) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510458380) (lf 1144006672785145896) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 135804653068487) (lf 8265105227498765598796) (lf 135804653068487) (lf 135804653068487)) (node (lf 210015244697694) (lf 7231871351402665394188) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 2214731785) (lf 737334) (lf 2214731785) (lf 2214731785)) (node (lf 4362526773) (lf 954862082686631988) (lf 4362526773) (lf 4362526773)) (node (lf 53332689952801) (lf 1026943867054456922) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 8781559987581718446100) (lf 3309867) (lf 3309867))) (node (node (lf 18143888187405) (lf 126458199326806) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 1035933474257109046) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999657) (lf 5460866824533992112136) (lf 16711999657) (lf 16711999657)) (node (lf 3490145) (lf 7453277327278972731424) (lf 3490145) (lf 3490145))) (node (node (lf 125905424130181) (lf 963856087936204828) (lf 125905424130181) (lf 125905424130181)) (node (lf 1712331) (lf 8855446063959214129210) (lf 1712331) (lf 1712331)) (node (lf 16175194289) (lf 8781415865796572561416) (lf 16175194289) (lf 16175194289)) (node (lf 756690501989793803) (lf 7453367404769078444074) (lf 756690501989793803) (lf 756690501989793803)))) (node (node (node (lf 11074183301) (lf 105564391079976) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 8486529186987256873000) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 9150621000632472748108) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 7674728317161321299980) (lf 3227913) (lf 3227913))) (node (node (lf 12013723795) (lf 126456320278586) (lf 12013723795) (lf 12013723795)) (node (lf 172627285393434) (lf 1008905279020531764) (lf 172627285393434) (lf 172627285393434)) (node (lf 15504023779) (lf 1144042956669141082) (lf 15504023779) (lf 15504023779)) (node (lf 3178809) (lf 7231916392896497319958) (lf 3178809) (lf 3178809))) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 14430036163) (lf 116554273030198) (lf 14430036163) (lf 14430036163)) (node (lf 131407546245347) (lf 7305577260705321746440) (lf 131407546245347) (lf 131407546245347)) (node (lf 3539307) (lf 7969741127546529169444) (lf 3539307) (lf 3539307))) (node (node (lf 127004935774371) (lf 954848888949997596) (lf 127004935774371) (lf 127004935774371)) (node (lf 62128917192721) (lf 1080969471202115648) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007219) (lf 7969885227341442498568) (lf 2007219) (lf 2007219)) (node (lf 837768490630152203) (lf 7674737344151785357360) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 11275411588) (lf 11543314476) (lf 11275411588) (lf 11275411588)) (node (lf 132503030833321) (lf 1035922479140749356) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 8412724220483030745172) (lf 6376087579) (lf 6376087579)) (node (lf 3195157) (lf 6051225691885624573972) (lf 3195157) (lf 3195157))) (node (node (lf 117110136283269) (lf 139650862661696) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460897) (lf 963869282344288308) (lf 12953460897) (lf 12953460897)) (node (lf 15369789637) (lf 8855473108646722584676) (lf 15369789637) (lf 15369789637)) (node (lf 3178821) (lf 8191327228716233981974) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 139654620758136) (lf 2886000675) (lf 2886000675)) (node (lf 12101424440460528091144) (lf 125351037190198) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16175177957) (lf 6272586614173472079880) (lf 16175177957) (lf 16175177957)) (node (lf 3539315) (lf 8191264186018032074788) (lf 3539315) (lf 3539315))) (node (node (lf 3288670217) (lf 9150593952646429409308) (lf 3288670217) (lf 3288670217)) (node (lf 14295916739) (lf 1053958868151468104) (lf 14295916739) (lf 14295916739)) (node (lf 2023543) (lf 6272559594774731063308) (lf 2023543) (lf 2023543)) (node (lf 105559156588555) (lf 8781587035567761784900) (lf 105559156588555) (lf 105559156588555))))) (node (node (node (node (lf 548883) (lf 128649974726667) (lf 548883) (lf 548883)) (node (lf 102266125508770) (lf 1035920280117493800) (lf 102266125508770) (lf 102266125508770)) (node (lf 48934106488855) (lf 1053968763756265544) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130777) (lf 7305604284502109274124) (lf 16712130777) (lf 16712130777))) (node (node (lf 139275) (lf 125356405981236) (lf 139275) (lf 139275)) (node (lf 3557072917) (lf 1035922479141044268) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701911) (lf 1053959967663145046) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309861) (lf 7969786154746709934100) (lf 3309861) (lf 3309861))) (node (node (lf 85232590831888008332066826) (lf 117661971955796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042021443) (lf 8634112153373526245428) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577781927) (lf 1103492970118201376) (lf 16577781927) (lf 16577781927)) (node (lf 3473749) (lf 7969903251635556663322) (lf 3473749) (lf 3473749))) (node (node (lf 88255274378863047984037892) (lf 1053928081825644572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323595) (lf 102260621770810) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485287) (lf 6494001586253917896712) (lf 140203773485287) (lf 140203773485287)) (node (lf 12885426187) (lf 7969885243834116915238) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 2483134469) (lf 10469720092) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 8486421100596199784488) (lf 130304007577771) (lf 130304007577771)) (node (lf 8191327264458147414166) (lf 1053954470105006156) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1148555360443678942) (lf 7231889365801174908940) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5436088337) (lf 15704342582) (lf 5436088337) (lf 5436088337)) (node (lf 8120705079) (lf 1026919677798301748) (lf 8120705079) (lf 8120705079)) (node (lf 123710025179345) (lf 1117015860944044122) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 7453178242589612261398) (lf 3457325) (lf 3457325))) (node (node (lf 86322065875085) (lf 139652339056726) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964839618) (lf 117653516124214) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712081577) (lf 6124949611188743929864) (lf 16712081577) (lf 16712081577)) (node (lf 3424613) (lf 7969876233336327274528) (lf 3424613) (lf 3424613))) (node (node (lf 6641602578041397330052) (lf 1053928081825792028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663175) (lf 7822338327135587500096) (lf 1663175) (lf 1663175)) (node (lf 132507057660081) (lf 7674638242969750470664) (lf 132507057660081) (lf 132507057660081)) (node (lf 810740295393411083) (lf 7674737340853250474026) (lf 810740295393411083) (lf 810740295393411083)))) (node (node (node (lf 188423) (lf 117659019165736) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 7822230229749414133804) (lf 7449468971) (lf 7449468971)) (node (lf 123709622509781) (lf 8412679184486756958292) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178765) (lf 7674737324360576057356) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 139650460008506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824091) (lf 918833286070501428) (lf 12550824091) (lf 12550824091)) (node (lf 15772475619) (lf 8486529217773582450784) (lf 15772475619) (lf 15772475619)) (node (lf 3309881) (lf 7969786155846221561878) (lf 3309881) (lf 3309881))) (node (node (lf 10625756967207516225564) (lf 131956697071716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 126458200121538) (lf 1053958868151468086) (lf 126458200121538) (lf 126458200121538)) (node (lf 130307900334251) (lf 5903633718300100444168) (lf 130307900334251) (lf 130307900334251)) (node (lf 3342703) (lf 7231916400593078714404) (lf 3342703) (lf 3342703))) (node (node (lf 15436415143) (lf 8855392004271011168284) (lf 15436415143) (lf 15436415143)) (node (lf 12396716473473078722576) (lf 8634103152771341254720) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023603) (lf 8191264170624869285896) (lf 2023603) (lf 2023603)) (node (lf 954862082686615563) (lf 8191264192615101841456) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 221195) (lf 11543461932) (lf 221195) (lf 221195)) (node (lf 131953275011240) (lf 954857684640268332) (lf 131953275011240) (lf 131953275011240)) (node (lf 12765570287405265141786) (lf 9150593983432754987092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 6051252713483388846100) (lf 3227927) (lf 3227927))) (node (node (lf 954862087049461892) (lf 737352) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5033730115) (lf 9371909858729212428340) (lf 5033730115) (lf 5033730115)) (node (lf 15906676901) (lf 1103492968507588616) (lf 15906676901) (lf 15906676901)) (node (lf 3211591) (lf 7674566195271317061658) (lf 3211591) (lf 3211591))) (node (node (lf 15235063971) (lf 774704901438930972) (lf 15235063971) (lf 15235063971)) (node (lf 12175256454401242972170) (lf 136347495645238) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 15906676909) (lf 6051252706886319079432) (lf 15906676909) (lf 15906676909)) (node (lf 3424633) (lf 7453250308979743342630) (lf 3424633) (lf 3424633))) (node (node (lf 11342766217) (lf 9371999917527620468764) (lf 11342766217) (lf 11342766217)) (node (lf 963886882651390098) (lf 1008923970718318664) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447)) (node (lf 116553870278667) (lf 8191291226307494019142) (lf 116553870278667) (lf 116553870278667))))) (node (node (node (node (lf 1335429) (lf 1080989262411497483) (lf 1335429) (lf 1335429)) (node (lf 128655344099490) (lf 864783493472190504) (lf 128655344099490) (lf 128655344099490)) (node (lf 122610110882003) (lf 8265096220299510841420) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056379) (lf 6051252709085342334988) (lf 2056379) (lf 2056379))) (node (node (lf 385035) (lf 136351522422836) (lf 385035) (lf 385035)) (node (lf 134152566751380) (lf 1144008871808548908) (lf 134152566751380) (lf 134152566751380)) (node (lf 12913288357932668993566) (lf 8855446079352376918102) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3227943) (lf 7674728321559367811092) (lf 3227943) (lf 3227943))) (node (node (lf 12483526811) (lf 126458065109076) (lf 12483526811) (lf 12483526811)) (node (lf 55530236715013) (lf 864793387331960886) (lf 55530236715013) (lf 55530236715013)) (node (lf 135805726941351) (lf 1130514568285077542) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424599) (lf 8191291202118238208026) (lf 3424599) (lf 3424599))) (node (node (lf 125905424130211) (lf 8855274910680699322396) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912724033677) (lf 8855392020763685584954) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374758) (lf 7674593206973476683784) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 14227767307) (lf 8781559997477323096102) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 4630814725) (lf 128653330300956) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 8265096200508301541416) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 8486511192379956658252) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7969759128750899150860) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 105565599039546) (lf 1812111379) (lf 1812111379)) (node (lf 8120606761) (lf 8486340042399976734772) (lf 8120606761) (lf 8120606761)) (node (lf 123709958062240) (lf 1080989262411497562) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244337) (lf 7453223278585886048278) (lf 3244337) (lf 3244337))) (node (node (lf 86321998758028) (lf 15704342618) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276964839556) (lf 126450682888246) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136355549855912) (lf 7305541231908302716936) (lf 136355549855912) (lf 136355549855912)) (node (lf 3359079) (lf 8191264183819008819232) (lf 3359079) (lf 3359079))) (node (node (lf 8412526040113757855876) (lf 918820091930968092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1958087) (lf 8412670166292385923136) (lf 1958087) (lf 1958087)) (node (lf 974899) (lf 7305793433487435923464) (lf 974899) (lf 974899)) (node (lf 954855485616750603) (lf 8191264189316566958122) (lf 954855485616750603) (lf 954855485616750603)))) (node (node (node (lf 9740061023700435124228) (lf 126455112319016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695672361) (lf 9150395803058917769260) (lf 62125695672361) (lf 62125695672361)) (node (lf 1117015867454570708) (lf 9371909876321398472788) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293453) (lf 7969903243938975268876) (lf 3293453) (lf 3293453))) (node (node (lf 10182981046450943836164) (lf 117660629778496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1573050) (lf 954862083089530932) (lf 1573050) (lf 1573050)) (node (lf 15772442787) (lf 9371972933313251541088) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 7969876227838769135638) (lf 3440955) (lf 3440955))) (node (node (lf 12886220956) (lf 131956831289446) (lf 12886220956) (lf 12886220956)) (node (lf 48933703852103) (lf 117653784674358) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234498218) (lf 7231799291609604079624) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3457393) (lf 7969786163542802956324) (lf 3457393) (lf 3457393))) (node (node (lf 2751782949) (lf 1026906483659063324) (lf 2751782949) (lf 2751782949)) (node (lf 131956429430988) (lf 112156226453576) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859795) (lf 8781587002582412951560) (lf 1859795) (lf 1859795)) (node (lf 1080962874132037643) (lf 8191327243009885143088) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 42334217805837) (lf 128654404042796) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 745501) (lf 9371972926716181774420) (lf 745501) (lf 745501)) (node (lf 3195163) (lf 7231862348601457147924) (lf 3195163) (lf 3195163))) (node (node (lf 10256777031044682629126) (lf 15704342600) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277955) (lf 1053941275965472820) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1103492968776024076) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 7674593216869081333786) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 810733698457960476) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 1053965465221333046) (lf 13758980291) (lf 13758980291)) (node (lf 62129856929895) (lf 7453205256490795139080) (lf 62129856929895) (lf 62129856929895)) (node (lf 3219847) (lf 7453277330577507614758) (lf 3219847) (lf 3219847))) (node (node (lf 11879653513) (lf 8486276985408123666472) (lf 11879653513) (lf 11879653513)) (node (lf 119311307530437) (lf 125351037190216) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 8781316788803793485836) (lf 7986798679) (lf 7986798679)) (node (lf 112156226453515) (lf 8781650087062056714310) (lf 112156226453515) (lf 112156226453515)))))) (node (node (node (node (node (lf 155653) (lf 1026937269984591883) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 9371756729744811786280) (lf 58827831894059) (lf 58827831894059)) (node (lf 1098997070630109332) (lf 139646433181768) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130775) (lf 7674521151578461880332) (lf 16712130775) (lf 16712130775))) (node (node (lf 112710479093893) (lf 105565196386356) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170915) (lf 8855392013067104190508) (lf 12148170915) (lf 12148170915)) (node (lf 696349) (lf 9150639019429028773972) (lf 696349) (lf 696349)) (node (lf 3211553) (lf 7453232284685629177876) (lf 3211553) (lf 3211553))) (node (node (lf 1753239) (lf 117661435084876) (lf 1753239) (lf 1753239)) (node (lf 15235342531) (lf 8486511179185817124916) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 1130494776270176282) (lf 16040911075) (lf 16040911075)) (node (lf 3195211) (lf 7453277323980437848090) (lf 3195211) (lf 3195211))) (node (node (lf 55528894275619) (lf 864776894657511452) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 1053967664244621366) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 7231862342004387381256) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3441023) (lf 7305793449980110340134) (lf 3441023) (lf 3441023)))) (node (node (node (lf 106663500726404) (lf 10469425180) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055082509) (lf 1026913080728682536) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804250415255) (lf 9150539935839179931724) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975227999) (lf 7453223273088327909388) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2214731789) (lf 13690830902) (lf 2214731789) (lf 2214731789)) (node (lf 3691307031) (lf 9371981911925203976236) (lf 3691307031) (lf 3691307031)) (node (lf 139653010940118) (lf 8855473100950141190230) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195179) (lf 7969885233938512265236) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 14362034262) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 105559156588598) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023721) (lf 1130525563669954602) (lf 15504023721) (lf 15504023721)) (node (lf 3318163) (lf 7453232291282698944544) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 8265006121918684200988) (lf 125905692598437) (lf 125905692598437)) (node (lf 1062963875027697804) (lf 1080966172667232314) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657386792661942320) (lf 7231889363602151653384) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 15704342539) (lf 7453277332776530870314) (lf 15704342539) (lf 15704342539)))) (node (node (node (lf 10000375941) (lf 98967321215016) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 1053934678895706152) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769431) (lf 8486529206778466173004) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 7969786150348663422988) (lf 3482023) (lf 3482023))) (node (node (lf 12013707411) (lf 12482986042) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 954862082686779444) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 1117019159478976602) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 7674593214670058078230) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (node (lf 12027736542807803314182) (lf 1008918473160097846) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1630363545429098538) (lf 5903624711100845686792) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391851) (lf 7231871364596804927524) (lf 3391851) (lf 3391851))) (node (node (lf 88859811084653856798556166) (lf 8855355975473992138780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418185) (lf 1026926274868363328) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023669) (lf 8781532959386884407304) (lf 2023669) (lf 2023669)) (node (lf 94564040146955) (lf 7674728336952530599984) (lf 94564040146955) (lf 94564040146955)))) (node (node (node (lf 11275411588) (lf 98967589650476) (lf 11275411588) (lf 11275411588)) (node (lf 91882494582086001678942224) (lf 94564040228908) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136354476007636) (lf 1080980466318393428) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293455) (lf 7453160227091591118868) (lf 3293455) (lf 3293455))) (node (node (lf 99516339626117) (lf 128655746220096) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581121) (lf 8855392017465150701620) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 9150639026026098540640) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473729) (lf 7969930271034297679894) (lf 3473729) (lf 3473729))) (node (node (lf 1335331) (lf 139653681234026) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 1117010363385823286) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 8191029983444245594120) (lf 15906726117) (lf 15906726117)) (node (lf 3424627) (lf 7674737337554715590692) (lf 3424627) (lf 3424627))) (node (node (lf 3288670245) (lf 1144000075715526684) (lf 3288670245) (lf 3288670245)) (node (lf 6107619411) (lf 1008922871206674504) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 5903624713299868942348) (lf 2007269) (lf 2007269)) (node (lf 6040240139) (lf 7969903274725300846660) (lf 6040240139) (lf 6040240139))))) (node (node (node (node (lf 286731) (lf 1026938369496236043) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 92365016973352) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761367) (lf 1117015860944044104) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723990) (lf 6272586616372495335436) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 112161729912964) (lf 117659824472116) (lf 112161729912964) (lf 112161729912964)) (node (lf 837768498751226002) (lf 8265105209906579554348) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332690034775) (lf 9372062998708729348180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7969759133148945661972) (lf 3195173) (lf 3195173))) (node (node (lf 32437673615379) (lf 128656551526476) (lf 32437673615379) (lf 32437673615379)) (node (lf 1613893) (lf 9371954894725486215220) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1130514567479771162) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 7674737332057157451802) (lf 3244369) (lf 3244369))) (node (node (lf 55528894341157) (lf 85767947206684) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436448837) (lf 1144046255204073526) (lf 5436448837) (lf 5436448837)) (node (lf 140203907735787) (lf 7969732104954111623176) (lf 140203907735787) (lf 140203907735787)) (node (lf 11543085067) (lf 8191237165519779430438) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 2483101701) (lf 112160655638556) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 7822338313941447966760) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 122609976533143) (lf 1008918473160212556) (lf 122609976533143) (lf 122609976533143)) (node (lf 210015244632158) (lf 7453232280287582666764) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 3288473609) (lf 15033172022) (lf 3288473609) (lf 3288473609)) (node (lf 3691421737) (lf 963869282075590708) (lf 3691421737) (lf 3691421737)) (node (lf 6510223393) (lf 1035951066443415642) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 7969930269934786052116) (lf 3375405) (lf 3375405))) (node (node (lf 2214830093) (lf 128657222615126) (lf 2214830093) (lf 2214830093)) (node (lf 117111747289221) (lf 1080969471201902646) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081637) (lf 5534653800828964536328) (lf 16712081637) (lf 16712081637)) (node (lf 3514795) (lf 7305793446681575456800) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 85767947354140) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712327) (lf 9371954898024021098554) (lf 1712327) (lf 1712327)) (node (lf 132507191877809) (lf 7231916385199915925512) (lf 132507191877809) (lf 132507191877809)) (node (lf 810733698323546123) (lf 7674728333653995716650) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 13221666949) (lf 11274879016) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 9371999924124690235432) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 9372062994310682837068) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 7969876222341210996748) (lf 3260681) (lf 3260681))) (node (node (lf 14161207443) (lf 128655343566906) (lf 14161207443) (lf 14161207443)) (node (lf 172627285327898) (lf 1026919677798449204) (lf 172627285327898) (lf 172627285327898)) (node (lf 15772459235) (lf 1117024657037197402) (lf 15772459235) (lf 15772459235)) (node (lf 3211577) (lf 7305703369191469744150) (lf 3211577) (lf 3211577))) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503777987) (lf 1008922871206674486) (lf 15503777987) (lf 15503777987)) (node (lf 131407546245323) (lf 7453151213295266594824) (lf 131407546245323) (lf 131407546245323)) (node (lf 3244399) (lf 8781397866791225835556) (lf 3244399) (lf 3244399))) (node (node (lf 11275657378) (lf 8265096193911231774748) (lf 11275657378) (lf 11275657378)) (node (lf 12396644407632368042000) (lf 1116998268757950528) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056439) (lf 8191246156226359771144) (lf 2056439) (lf 2056439)) (node (lf 864790088797028363) (lf 7969885249331675054128) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 1376393) (lf 112161729380396) (lf 1376393) (lf 1376393)) (node (lf 132504104607917) (lf 864785691287486508) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586635) (lf 8486511196778003169364) (lf 6107586635) (lf 6107586635)) (node (lf 3227925) (lf 7453178241490100633620) (lf 3227925) (lf 3227925))) (node (node (lf 810733704834072708) (lf 13690830920) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953452704) (lf 8412679166894570913844) (lf 12953452704) (lf 12953452704)) (node (lf 15369789605) (lf 9371981942711529554020) (lf 15369789605) (lf 15369789605)) (node (lf 3293509) (lf 8781623039076013375510) (lf 3293509) (lf 3293509))) (node (node (lf 11208532131) (lf 756690502929416220) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039078920) (lf 126450683035702) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175177933) (lf 6493947543058389352456) (lf 16175177933) (lf 16175177933)) (node (lf 3252619) (lf 7969930278730879074340) (lf 3252619) (lf 3252619))) (node (node (lf 97318121824421) (lf 9371954881531346681884) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295916691) (lf 1117009263874179144) (lf 14295916691) (lf 14295916691)) (node (lf 8523817079) (lf 6493920523659648335884) (lf 8523817079) (lf 8523817079)) (node (lf 1026926274868150283) (lf 8191327254005001420868) (lf 1026926274868150283) (lf 1026926274868150283))))) (node (node (node (node (lf 548899) (lf 131948912263179) (lf 548899) (lf 548899)) (node (lf 128654404575394) (lf 1144006672784998440) (lf 128654404575394) (lf 128654404575394)) (node (lf 52232641372183) (lf 1144040757645852744) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437720) (lf 7453178237092054122508) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 253969) (lf 126455917625396) (lf 253969) (lf 253969)) (node (lf 1387137825643986964) (lf 1053936877918961708) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690001951) (lf 1080981565830021206) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326245) (lf 8781442893991406600212) (lf 3326245) (lf 3326245))) (node (node (lf 85232590957989897410068490) (lf 14227816532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 9150639001836842729524) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 1130514567882424352) (lf 15503777959) (lf 15503777959)) (node (lf 3490133) (lf 8191264180520473935898) (lf 3490133) (lf 3490133))) (node (node (lf 88255274414891845003001860) (lf 1080949679992520732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886871749) (lf 9150503897146556252218) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943847) (lf 7231871349203642138632) (lf 16040943847) (lf 16040943847)) (node (lf 589831) (lf 7674755353052736733222) (lf 589831) (lf 589831)))) (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 8855355982071061905448) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798002144061571222) (lf 1080976068271882316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 7305676342096147333132) (lf 3162371) (lf 3162371))) (node (node (lf 5436219409) (lf 16107044918) (lf 5436219409) (lf 5436219409)) (node (lf 8120623145) (lf 1144013269854765108) (lf 8120623145) (lf 8120623145)) (node (lf 123710025179297) (lf 1144037459110920282) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522861) (lf 6051252714582900473878) (lf 3522861) (lf 3522861))) (node (node (lf 88521223348365) (lf 15033172058) (lf 88521223348365) (lf 88521223348365)) (node (lf 954875284410613892) (lf 6040387638) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549855972) (lf 6272523563778688778248) (lf 136355549855972) (lf 136355549855972)) (node (lf 3457381) (lf 7453376406470775062560) (lf 3457381) (lf 3457381))) (node (node (lf 8412526040113757855906) (lf 1116978477548503068) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1827019) (lf 918839883140268096) (lf 1827019) (lf 1827019)) (node (lf 16174948529) (lf 7969786148149640167432) (lf 16174948529) (lf 16174948529)) (node (lf 92362600939531) (lf 7969885246033140170794) (lf 92362600939531) (lf 92362600939531)))) (node (node (node (lf 319495) (lf 11275026472) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 810742496966901804) (lf 7449468967) (lf 7449468967)) (node (lf 136903762043093) (lf 8486466160781729382484) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195149) (lf 7969885229540465754124) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 12885491776) (lf 1220629) (lf 1220629)) (node (lf 12550758555) (lf 8265060178308352278580) (lf 12550758555) (lf 12550758555)) (node (lf 15504007363) (lf 8634103170363527299168) (lf 15504007363) (lf 15504007363)) (node (lf 3326265) (lf 7305793441184017317910) (lf 3326265) (lf 3326265))) (node (node (lf 10625756967207516225552) (lf 136354743648356) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453701) (lf 1080980466318344246) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900137643) (lf 6051207670890045292552) (lf 130307900137643) (lf 130307900137643)) (node (lf 3375473) (lf 7305703376888051138596) (lf 3375473) (lf 3375473))) (node (node (lf 15436406946) (lf 9150539909450900865052) (lf 15436406946) (lf 15436406946)) (node (lf 15101206733) (lf 9371972915721065496640) (lf 15101206733) (lf 15101206733)) (node (lf 2056419) (lf 8781559980984648679432) (lf 2056419) (lf 2056419)) (node (lf 1008905279020367883) (lf 8781560002974881234992) (lf 1008905279020367883) (lf 1008905279020367883)))) (node (node (node (lf 352267) (lf 123156845821996) (lf 352267) (lf 352267)) (node (lf 131954281685164) (lf 94564040376364) (lf 131954281685164) (lf 131954281685164)) (node (lf 794715) (lf 9371954912317672259668) (lf 794715) (lf 794715)) (node (lf 3277079) (lf 7305631310497920057364) (lf 3277079) (lf 3277079))) (node (node (lf 954862087519248516) (lf 15033172040) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5033746499) (lf 1008905279020679220) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 1103463281961631756) (lf 15369543845) (lf 15369543845)) (node (lf 3227975) (lf 7453223280784909303834) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 7527046286976412385308) (lf 11476983971) (lf 11476983971)) (node (lf 12175328511995280900106) (lf 139646433181750) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906480301) (lf 6125039683181291503624) (lf 15906480301) (lf 15906480301)) (node (lf 3449251) (lf 7674611237864660615206) (lf 3449251) (lf 3449251))) (node (node (lf 97318121808009) (lf 9372062967922403770396) (lf 97318121808009) (lf 97318121808009)) (node (lf 1744981) (lf 1117010363385823304) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679)) (node (lf 6040387595) (lf 8781587036667273412678) (lf 6040387595) (lf 6040387595))))) (node (node (node (node (lf 1597573) (lf 1144039658134208523) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 918826688061177896) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 8412670172889455689804) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056429) (lf 6125039685380314759180) (lf 2056429) (lf 2056429))) (node (node (lf 385031) (lf 139650057355316) (lf 385031) (lf 385031)) (node (lf 1098977826827436180) (lf 8412724198492798189612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321431) (lf 9150593984532266614870) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 7969876226739257507860) (lf 3260711) (lf 3260711))) (node (node (lf 102265051635858) (lf 128657088397396) (lf 102265051635858) (lf 102265051635858)) (node (lf 55531042086981) (lf 102259413696566) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 1130512369530224682) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490135) (lf 7231862355198526914592) (lf 3490135) (lf 3490135))) (node (node (lf 99517413499043) (lf 9371783744745506291740) (lf 99517413499043) (lf 99517413499043)) (node (lf 130306155323533) (lf 9371900854828492554298) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 7969741112153366380552) (lf 1974385) (lf 1974385)) (node (lf 737291) (lf 7969930279830390702118) (lf 737291) (lf 737291)))) (node (node (node (lf 9463472261) (lf 131951865233436) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 8412670153098246389800) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348821) (lf 8634085144969901506636) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 7231916387398939181068) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 12482838586) (lf 1812127763) (lf 1812127763)) (node (lf 8120705065) (lf 7822284277342989189172) (lf 8120705065) (lf 8120705065)) (node (lf 123709957996704) (lf 1117018059967332442) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309873) (lf 7674584207470803320854) (lf 3309873) (lf 3309873))) (node (node (lf 87971467526284) (lf 16107044954) (lf 87971467526284) (lf 87971467526284)) (node (lf 1630279) (lf 131948912115766) (lf 1630279) (lf 1630279)) (node (lf 136355549839528) (lf 7453115184498247565320) (lf 136355549839528) (lf 136355549839528)) (node (lf 3408231) (lf 8781559994178788212768) (lf 3408231) (lf 3408231))) (node (node (lf 1368103) (lf 8265060165114212745244) (lf 1368103) (lf 1368103)) (node (lf 1958111) (lf 8634031095177303195712) (lf 1958111) (lf 1958111)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091)) (node (lf 92365016858635) (lf 8781559999676346351658) (lf 92365016858635) (lf 92365016858635)))) (node (node (node (lf 9740205138888510980100) (lf 128654135607336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 864785690750533676) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159866687700) (lf 1008922871206723668) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162383) (lf 8191264172823892541452) (lf 3162383) (lf 3162383))) (node (node (lf 10182981059645083369476) (lf 12885639232) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17047224506) (lf 8265096207105371308084) (lf 17047224506) (lf 17047224506)) (node (lf 8634112179769926238370) (lf 8634112177562782056544) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473723) (lf 8781532967083465801750) (lf 3473723) (lf 3473723))) (node (node (lf 15033704604) (lf 136354877866086) (lf 15033704604) (lf 15033704604)) (node (lf 44535120453641) (lf 1008923970718318646) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 7305586267904576503816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3482023) (lf 7305793448880598712356) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 1035913683048022044) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 1008918473160097864) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8191327221019652587528) (lf 1859763) (lf 1859763)) (node (lf 1116991671687872523) (lf 7674737355146901635140) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 80999653353768227677749252) (lf 131952938975276) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 7896161321232462676012) (lf 3691421747) (lf 3691421747)) (node (lf 794709) (lf 8634112170965712289876) (lf 794709) (lf 794709)) (node (lf 3244315) (lf 7305649324896429572116) (lf 3244315) (lf 3244315))) (node (node (lf 10256777044239291965446) (lf 16107044936) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13624713411) (lf 1080962874132348980) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 1103492969312894996) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408201) (lf 7231889373497756303386) (lf 3408201) (lf 3408201))) (node (node (lf 15235113123) (lf 7527082315773431414812) (lf 15235113123) (lf 15235113123)) (node (lf 15772262603) (lf 1080987063388209206) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574827) (lf 7674566185375712411656) (lf 69826572574827) (lf 69826572574827)) (node (lf 3416479) (lf 7674638259462424887334) (lf 3416479) (lf 3416479))) (node (node (lf 792726454291169416) (lf 810740295527727144) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311307530389) (lf 126450683035720) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 5903633720499123699724) (lf 7986798647) (lf 7986798647)) (node (lf 1008918473160097803) (lf 8781650092559614853200) (lf 1008918473160097803) (lf 1008918473160097803)))))) (node (node (node (node (node (lf 286725) (lf 1053958868151468043) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 92363809013800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9002984002601856041108) (lf 1026943867054456904) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 7969669056758351577100) (lf 17114783975) (lf 17114783975))) (node (node (lf 112711552966797) (lf 12080185396) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 9150539918246993887276) (lf 12148170899) (lf 12148170899)) (node (lf 630813) (lf 9371999948313946046548) (lf 630813) (lf 630813)) (node (lf 3244321) (lf 7674593213570546450452) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 13690945612) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 8634085131775761973300) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 1130496975293464602) (lf 15504007367) (lf 15504007367)) (node (lf 3342667) (lf 7453367395972985421850) (lf 3342667) (lf 3342667))) (node (node (lf 29140078370853) (lf 85766739247132) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 1080989262411497526) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584177088541573166) (lf 7305649318299359805448) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3473791) (lf 7453367402570055188518) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (node (lf 1351106279510458404) (lf 1053934678895558696) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122609976631495) (lf 9371900864724097204300) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563640414) (lf 7969732107153134878732) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3288473613) (lf 14227767350) (lf 3288473613) (lf 3288473613)) (node (lf 7986405415) (lf 9150666019036560490540) (lf 7986405415) (lf 7986405415)) (node (lf 1843297) (lf 9371981935014948159574) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 7674755343157132083220) (lf 3244331) (lf 3244331))) (node (node (lf 2214830107) (lf 123159664394326) (lf 2214830107) (lf 2214830107)) (node (lf 125907840311491) (lf 1008911876090232886) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712081639) (lf 1103496271471706186) (lf 16712081639) (lf 16712081639)) (node (lf 3342687) (lf 7231889376796291186720) (lf 3342687) (lf 3342687))) (node (node (lf 99517145063557) (lf 918820090991411228) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062962225558880396) (lf 1144016568389943354) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 202317723467824) (lf 7453250292487068925960) (lf 202317723467824) (lf 202317723467824)) (node (lf 16107044875) (lf 7969786166841337839658) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 11074117765) (lf 11274731560) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1080956277062582312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882121) (lf 8855464088253328293964) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 7305793435686459179020) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 123157785346106) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 963869282075738164) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 1080992560946430042) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 7453250300183650320406) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 128657893703776) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504451858438) (lf 1026932871938015286) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1630363545428901930) (lf 6051198663690790535176) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3441003) (lf 7453232293481722200100) (lf 3441003) (lf 3441003))) (node (node (lf 88859811120685952419553286) (lf 9150503880653881835548) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192781) (lf 1035933474257322048) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 7453376393276635529224) (lf 2007267) (lf 2007267)) (node (lf 1026915279751708683) (lf 7969876242132420296752) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1122436) (lf 11543167020) (lf 1122436) (lf 1122436)) (node (lf 91882494649641645491159056) (lf 1008900880973873196) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6376087635) (lf 1117009263874228308) (lf 6376087635) (lf 6376087635)) (node (lf 3326223) (lf 7674521155976508391444) (lf 3326223) (lf 3326223))) (node (node (lf 117108525670533) (lf 131954281152576) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362477601) (lf 9150539922645040398388) (lf 4362477601) (lf 4362477601)) (node (lf 1603336999258325028) (lf 9371999954911015813216) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522881) (lf 8191291199919214952470) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 136355548954736) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1144031961552699446) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726093) (lf 8781325793804024987656) (lf 15906726093) (lf 15906726093)) (node (lf 3473779) (lf 7969885242734605287460) (lf 3473779) (lf 3473779))) (node (node (lf 26940786647049) (lf 8634085118581622439964) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151123) (lf 1026937269984591944) (lf 5839151123) (lf 5839151123)) (node (lf 2007253) (lf 6051198665889813790732) (lf 2007253) (lf 2007253)) (node (lf 136347495350283) (lf 7969930296323065118788) (lf 136347495350283) (lf 136347495350283))))) (node (node (node (node (lf 548875) (lf 123151745499147) (lf 548875) (lf 548875)) (node (lf 129205167038635) (lf 1008898681950617640) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232775721031) (lf 1144037459110920264) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 6493947545257412608012) (lf 2039929) (lf 2039929))) (node (node (lf 112161730035853) (lf 12080332852) (lf 112161730035853) (lf 112161730035853)) (node (lf 1482805) (lf 8486466138791496826924) (lf 1482805) (lf 1482805)) (node (lf 69825498701915) (lf 1008923970718351446) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 7231916391796985692180) (lf 3227941) (lf 3227941))) (node (node (lf 50031738740763) (lf 131955086458956) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530236715075) (lf 8486529193584326639668) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040911015) (lf 1130534358689366042) (lf 16040911015) (lf 16040911015)) (node (lf 3342673) (lf 7969885237237047148570) (lf 3342673) (lf 3342673))) (node (node (lf 55528894275589) (lf 1026906483658768412) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 7822284280641524072506) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 8781388844198808289288) (lf 16175194347) (lf 16175194347)) (node (lf 442379) (lf 7453376409769309945894) (lf 442379) (lf 442379)))) (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510409228) (lf 7896125290236420390952) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 135804116066455) (lf 1026932871938129996) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783967) (lf 7674593209172499939340) (lf 17114783967) (lf 17114783967))) (node (node (lf 5435957257) (lf 15301640246) (lf 5435957257) (lf 5435957257)) (node (lf 8120623157) (lf 98962086740020) (lf 8120623157) (lf 8120623157)) (node (lf 53332287299617) (lf 1053965465221333082) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 8191327227616722354196) (lf 3391789) (lf 3391789))) (node (node (lf 88521223397525) (lf 131955757547606) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311429) (lf 112155286896694) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175112361) (lf 5682227753418909384712) (lf 16175112361) (lf 16175112361)) (node (lf 3375461) (lf 7453367399271520305184) (lf 3375461) (lf 3375461))) (node (node (lf 125906229502117) (lf 1008892084880998428) (lf 125906229502117) (lf 125906229502117)) (node (lf 1827025) (lf 954868679756546112) (lf 1827025) (lf 1827025)) (node (lf 16175177937) (lf 7305703361494888349704) (lf 16175177937) (lf 16175177937)) (node (lf 85765531074571) (lf 7969876238833885413418) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 13221798021) (lf 112161460944936) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 810742494550982700) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769417) (lf 963886874530332756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 8781532961585907662860) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 131953878499386) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 1116991671688036404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 1144046255204073562) (lf 15369789635) (lf 15369789635)) (node (lf 3227961) (lf 7453277321781414592534) (lf 3227961) (lf 3227961))) (node (node (lf 10625612834976808796176) (lf 126459138850916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127008023044291) (lf 1026937269984591926) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407546245291) (lf 7674512142180183867400) (lf 131407546245291) (lf 131407546245291)) (node (lf 3285391) (lf 7453250307880231714852) (lf 3285391) (lf 3285391))) (node (node (lf 126455112851618) (lf 8486457122796149047324) (lf 126455112851618) (lf 126455112851618)) (node (lf 12396716465226405969936) (lf 1144019866924826688) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023651) (lf 8781541966586139164680) (lf 2023651) (lf 2023651)) (node (lf 98960878764043) (lf 7674755358550294872112) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 11275411588) (lf 116559775957036) (lf 11275411588) (lf 11275411588)) (node (lf 132504104607913) (lf 7822284272944942678060) (lf 132504104607913) (lf 132504104607913)) (node (lf 6107521051) (lf 8634085149367948017748) (lf 6107521051) (lf 6107521051)) (node (lf 3293461) (lf 7674539170375017906196) (lf 3293461) (lf 3293461))) (node (node (lf 954848892909928580) (lf 14227767368) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 8855401024664405458996) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 9372026979807314968678) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 6051252716781923729434) (lf 3342661) (lf 3342661))) (node (node (lf 11476967587) (lf 756690505345335324) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 128649974726710) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 7453178234893030866952) (lf 16175177901) (lf 16175177901)) (node (lf 3375481) (lf 6494019617145101828134) (lf 3375481) (lf 3375481))) (node (node (lf 11342766245) (lf 9150620974244193681436) (lf 11342766245) (lf 11342766245)) (node (lf 14430134467) (lf 1144030862041055304) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495)) (node (lf 1116998268757737483) (lf 8781623064364780814404) (lf 1116998268757737483) (lf 1116998268757737483))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433181703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344107691) (lf 837761894499958824) (lf 128655344107691) (lf 128655344107691)) (node (lf 103367511432038939215151174) (lf 1144042956669141064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 7674539165976971395084) (lf 2089211) (lf 2089211))) (node (node (lf 385041) (lf 128654940913716) (lf 385041) (lf 385041)) (node (lf 99517816152213) (lf 1080958476085837868) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451415) (lf 1144031961552732246) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407))) (node (node (lf 102814874558611) (lf 123159530176596) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 9150666023434607001652) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 1103492970386636836) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 8781559990880253329434) (lf 3359063) (lf 3359063))) (node (node (lf 95119098552483) (lf 1144000075715231772) (lf 95119098552483) (lf 95119098552483)) (node (lf 130305886871693) (lf 954865381624414266) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718443) (lf 7305658325498614562824) (lf 17114718443) (lf 17114718443)) (node (lf 589835) (lf 7969903258232626429990) (lf 589835) (lf 589835)))) (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 7896161319033439420456) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076770979996205891734) (lf 1117004865827717196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 16643981366) (lf 1204243) (lf 1204243)) (node (lf 4362510377) (lf 837768491569725492) (lf 4362510377) (lf 4362510377)) (node (lf 123709622460577) (lf 1035953265466703962) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178801) (lf 7453205264187376533526) (lf 3178801) (lf 3178801))) (node (node (lf 87971467575444) (lf 15301640282) (lf 87971467575444) (lf 87971467575444)) (node (lf 1026932878448541828) (lf 123151745351734) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131956832239784) (lf 6493884492663606050824) (lf 131956832239784) (lf 131956832239784)) (node (lf 3506533) (lf 7674737335355692335136) (lf 3506533) (lf 3506533))) (node (node (lf 8412490009117514285188) (lf 7822338307344378200092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1958091) (lf 7896161332227578953792) (lf 1958091) (lf 1958091)) (node (lf 1085498367919390896) (lf 8191147077034557440008) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 864783491727163403) (lf 7674755355251759988778) (lf 864783491727163403) (lf 864783491727163403)))) (node (node (node (lf 581639) (lf 123156577386536) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 8264952087519248678956) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 8634040113371674230868) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244301) (lf 8191246158425383026700) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 112163071557696) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126002723126591642) (lf 9150503893848021368884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007331) (lf 8855464099248444571744) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 7453367393773962166294) (lf 3359035) (lf 3359035))) (node (node (lf 10625756967207516209168) (lf 139653278580836) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933166964805) (lf 1117009263874179126) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 6272568599774962565128) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408241) (lf 7453277329477995986980) (lf 3408241) (lf 3408241))) (node (node (lf 1384489) (lf 963856088204754972) (lf 1384489) (lf 1384489)) (node (lf 16174948557) (lf 9371999937318829768768) (lf 16174948557) (lf 16174948557)) (node (lf 2056403) (lf 7969930263337716285448) (lf 2056403) (lf 2056403)) (node (lf 1026919677798285323) (lf 7969930285327948841008) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 614411) (lf 125355869110316) (lf 614411) (lf 614411)) (node (lf 131954281685160) (lf 1008900880974020652) (lf 131954281685160) (lf 131954281685160)) (node (lf 745557) (lf 8634103163766457532500) (lf 745557) (lf 745557)) (node (lf 3293463) (lf 7453205263087864905748) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 15301640264) (lf 1237015) (lf 1237015)) (node (lf 5570617411) (lf 1026919677798596660) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 1130484879725854732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260743) (lf 6494001596149522546714) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 8855211860285916020764) (lf 12013854883) (lf 12013854883)) (node (lf 12175328519691929477130) (lf 1026943867054456886) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8855504637150434525356) (lf 7231844327605877866504) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3473785) (lf 7231916401692590342182) (lf 3473785) (lf 3473785))) (node (node (lf 11879653541) (lf 774711498508697640) (lf 11879653541) (lf 11879653541)) (node (lf 5704818709) (lf 1144031961552699464) (lf 5704818709) (lf 5704818709)) (node (lf 8523800663) (lf 7969660049559096819724) (lf 8523800663) (lf 8523800663)) (node (lf 125351037042699) (lf 8191327255104513048646) (lf 125351037042699) (lf 125351037042699))))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 954855485617012776) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881943) (lf 8486457149184428113996) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007277) (lf 7231844329804901122060) (lf 2007277) (lf 2007277))) (node (node (lf 385055) (lf 12482723894) (lf 385055) (lf 385055)) (node (lf 134152566636692) (lf 8486511174787770613804) (lf 134152566636692) (lf 134152566636692)) (node (lf 140202833862871) (lf 9371954913417183887446) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309863) (lf 8781532965983954173972) (lf 3309863) (lf 3309863))) (node (node (lf 12483518610) (lf 131955623329876) (lf 12483518610) (lf 12483518610)) (node (lf 97926090784102505085681668) (lf 918839882200645686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 1103492970789290026) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342681) (lf 7305649331493499338784) (lf 3342681) (lf 3342681))) (node (node (lf 125906229436579) (lf 7527136358968959959068) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886822541) (lf 1008908577555562554) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856716849) (lf 8191102041038283653128) (lf 62129856716849) (lf 62129856716849)) (node (lf 15033171979) (lf 8191291208715307974694) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 10000343173) (lf 136349911810076) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 8634031081983163662376) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603593) (lf 8855446073854818779212) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 7305703363693911605260) (lf 3318163) (lf 3318163))) (node (node (lf 5570256915) (lf 112162668904506) (lf 5570256915) (lf 5570256915)) (node (lf 1405158271735988264) (lf 864790090541957172) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 123709555343520) (lf 1144039658134208602) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326257) (lf 8781388851895389683734) (lf 3326257) (lf 3326257))) (node (node (lf 2214846491) (lf 16643981402) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 136347495497782) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 7674476113383164837896) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 8191291205416773091360) (lf 3424615) (lf 3424615))) (node (node (lf 56628540153895) (lf 8412634117704157593628) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071978771065159878) (lf 9150539929242110165056) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 811059) (lf 7674728314962298044424) (lf 811059) (lf 811059)) (node (lf 1116985074618007563) (lf 8191291210914331230250) (lf 1116985074618007563) (lf 1116985074618007563)))) (node (node (node (lf 79791760605864921497911300) (lf 131952670539816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446953) (lf 94562832269356) (lf 62126769446953) (lf 62126769446953)) (node (lf 1117015867454570708) (lf 1026937269984641108) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211535) (lf 8191291194421656813580) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (node (lf 17047224506) (lf 8412670159695316156468) (lf 17047224506) (lf 17047224506)) (node (lf 1876069) (lf 8855473106447699329120) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7674737329858134196246) (lf 3522875) (lf 3522875))) (node (node (lf 123158188531868) (lf 139653412798566) (lf 123158188531868) (lf 123158188531868)) (node (lf 48933166964745) (lf 1026938369496236086) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224435015574619766954) (lf 7453160220494521352200) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3539313) (lf 7674728330355460833316) (lf 3539313) (lf 3539313))) (node (node (lf 3288670247) (lf 1053928081825939484) (lf 3288670247) (lf 3288670247)) (node (lf 5839167571) (lf 1117004865827602504) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8781623031379431981064) (lf 1728691) (lf 1728691)) (node (lf 1144013269854748683) (lf 7969885260326791331908) (lf 1144013269854748683) (lf 1144013269854748683)))) (node (node (node (lf 81000833945388945089052676) (lf 136350985551916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 954857685043019820) (lf 3959857203) (lf 3959857203)) (node (lf 794701) (lf 8855473099850629562452) (lf 794701) (lf 794701)) (node (lf 3277083) (lf 7453223277486374420500) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279781031942) (lf 16643981384) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 1116991671688183860) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 1130496975025029142) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457353) (lf 7305676349792728727578) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 7822230220953321111580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 1117015860944044086) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574823) (lf 6125057697579801018376) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359103) (lf 7969786164642314584102) (lf 3359103) (lf 3359103))) (node (node (lf 1400875) (lf 7822230227550390878248) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 128649974726728) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 7231799293808627335180) (lf 7986667575) (lf 7986667575)) (lf 1026932871938015243))))) (node (node (node (node (node (lf 548869) (lf 117653784674315) (lf 548869) (lf 548869)) (node (lf 90068884532267570048622602) (lf 918826688061030440) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1098995421161226388) (lf 1035951066443415624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783959) (lf 6051225687487578062860) (lf 17114783959) (lf 17114783959))) (node (node (lf 94568470126724) (lf 112162266251316) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550824099) (lf 9371900847131911159852) (lf 12550824099) (lf 12550824099)) (node (lf 12839366270349736509468) (lf 9150666041026793046100) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3277089) (lf 6494019607249497178132) (lf 3277089) (lf 3277089))) (node (node (lf 32437673631771) (lf 123158993305676) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235375299) (lf 8855446060660679245876) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 1130512368456482842) (lf 15504007335) (lf 15504007335)) (node (lf 3375437) (lf 7969876230037792391194) (lf 3375437) (lf 3375437))) (node (node (lf 55528357437477) (lf 918820090991263772) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 1144039658134208566) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584177088541540398) (lf 7453223270889304653832) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3506559) (lf 7674728331454972461094) (lf 3506559) (lf 3506559)))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 11068262641749675245580) (lf 1080956277062434856) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 118211661586583) (lf 963882476483821644) (lf 118211661586583) (lf 118211661586583)) (node (lf 210015244697710) (lf 6494001588452941152268) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 5435957261) (lf 14362001462) (lf 5435957261) (lf 5435957261)) (node (lf 7986405399) (lf 98960878780468) (lf 7986405399) (lf 7986405399)) (node (lf 53332690018385) (lf 9372026971011221946454) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 7969903248337021779988) (lf 3260715) (lf 3260715))) (node (node (lf 15944730714125) (lf 125358687682646) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 1026926274868150326) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175128745) (lf 1103503968053215306) (lf 16175128745) (lf 16175128745)) (node (lf 3473761) (lf 7453250305681208459296) (lf 3473761) (lf 3473761))) (node (node (lf 125906229469349) (lf 954848888547246108) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062963875027648652) (lf 8412724206189379584058) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175194349) (lf 7674611221371986198536) (lf 16175194349) (lf 16175194349)) (node (lf 16643981323) (lf 7305793452179133595690) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 13221601413) (lf 102265856147496) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 1116985074618417192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287332425) (lf 9150611993433217990732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 7453367388276404027404) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 125356808634426) (lf 10403111059) (lf 10403111059)) (node (lf 172627285393450) (lf 98962086887476) (lf 172627285393450) (lf 172627285393450)) (node (lf 6913024067) (lf 1117021358502264922) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 7969759134248457289750) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504384708614) (lf 963886874261880886) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1630361895557480490) (lf 7231790284410349322248) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3457387) (lf 7674593222366639472676) (lf 3457387) (lf 3457387))) (node (node (lf 88859811120685952352403462) (lf 9371864809538799108124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192777) (lf 1053947873035239488) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 7674737322161552801800) (lf 2007251) (lf 2007251)) (node (lf 98959670804491) (lf 7453376415266868084784) (lf 98959670804491) (lf 98959670804491)))) (node (node (node (lf 11275411588) (lf 105564659515436) (lf 11275411588) (lf 11275411588)) (node (lf 106114751766697) (lf 1026915279751790636) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087627) (lf 1144030862041104468) (lf 6376087627) (lf 6376087627)) (node (lf 3178773) (lf 7969669061156398088212) (lf 3178773) (lf 3178773))) (node (node (lf 117110136348821) (lf 136352327729216) (lf 117110136348821) (lf 117110136348821)) (node (lf 175926222913568) (lf 9371900851529957670964) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719848296484) (lf 9372026976508780085344) (lf 195719848296484) (lf 195719848296484)) (node (lf 3547567) (lf 8781587010278994346006) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 139654083887216) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039095364) (lf 123151745499190) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726061) (lf 5903651732698609958920) (lf 15906726061) (lf 15906726061)) (node (lf 3506547) (lf 7674755351953225105444) (lf 3506547) (lf 3506547))) (node (node (lf 2751766537) (lf 8855446047466539712540) (lf 2751766537) (lf 2751766537)) (node (lf 14430150867) (lf 1035944469373550664) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 6124985642184786214924) (lf 2007221) (lf 2007221)) (node (lf 918839882200645643) (lf 8191291225207982391364) (lf 918839882200645643) (lf 918839882200645643))))) (node (node (node (node (lf 286739) (lf 125351037190155) (lf 286739) (lf 286739)) (node (lf 129205167022243) (lf 1026913080728535080) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232775720983) (lf 1144039658134208584) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 7231817308207136849932) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187621) (lf 1008900880974168108) (lf 3557187621) (lf 3557187621)) (node (lf 53332690034719) (lf 1026938369496268886) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260709) (lf 7453277320681902964756) (lf 3260709) (lf 3260709))) (node (node (lf 85231410240267290920763402) (lf 136353133035596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412128323) (lf 9371972909123995729972) (lf 46734412128323) (lf 46734412128323)) (node (lf 16577781959) (lf 1130496975696117792) (lf 16577781959) (lf 16577781959)) (node (lf 3391829) (lf 7674755346455666966554) (lf 3391829) (lf 3391829))) (node (node (lf 88253503491431971867082756) (lf 1035913683047727132) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12248998395249496195084) (lf 954865381221662778) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114734831) (lf 6272640657369000624136) (lf 17114734831) (lf 17114734831)) (node (lf 12482723851) (lf 7674737338654227218470) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 1409392645) (lf 117658213859356) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 8412634124301227360296) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571270) (lf 1035940071327088716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114718431) (lf 7969741114352389636108) (lf 17114718431) (lf 17114718431))) (node (node (lf 3288604689) (lf 15435874358) (lf 3288604689) (lf 3288604689)) (node (lf 4362526761) (lf 1008905279020384308) (lf 4362526761) (lf 4362526761)) (node (lf 12986944728738332016672) (lf 1080987063388209242) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440941) (lf 6272586621870053474326) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397517) (lf 136353804124246) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 116553870278710) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711983273) (lf 6051162634893771505672) (lf 16711983273) (lf 16711983273)) (node (lf 3391845) (lf 7674728328156437577760) (lf 3391845) (lf 3391845))) (node (node (lf 125906229436549) (lf 1035913683047874588) (lf 125906229436549) (lf 125906229436549)) (node (lf 1958097) (lf 105559156654144) (lf 1958097) (lf 1958097)) (node (lf 16175177905) (lf 7453277314084833198088) (lf 16175177905) (lf 16175177905)) (node (lf 864776894657298443) (lf 7453376411968333201450) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 810742495758942252) (lf 3154468903) (lf 3154468903)) (node (lf 12691900407449987498068) (lf 8265105231896812109908) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3326217) (lf 7453376395475658784780) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 136351925076026) (lf 14161240211) (lf 14161240211)) (node (lf 12550824107) (lf 7822338320538517733428) (lf 12550824107) (lf 12550824107)) (node (lf 15369789603) (lf 1144050653250650202) (lf 15369789603) (lf 15369789603)) (node (lf 3277113) (lf 7674638250666331865110) (lf 3277113) (lf 3277113))) (node (node (lf 10625756950164884652048) (lf 128658162139236) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15503909063) (lf 1035944469373550646) (lf 15503909063) (lf 15503909063)) (node (lf 130307900334283) (lf 5682272789415183171592) (lf 130307900334283) (lf 130307900334283)) (node (lf 3309935) (lf 7969759141945038684196) (lf 3309935) (lf 3309935))) (node (node (lf 126455112851618) (lf 8634031075386093895708) (lf 126455112851618) (lf 126455112851618)) (node (lf 12396716473473078755344) (lf 8412724209487914467392) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023635) (lf 7674755336560062316552) (lf 2023635) (lf 2023635)) (node (lf 918833285130780683) (lf 7969903263730184568880) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 106507) (lf 117659287601196) (lf 106507) (lf 106507)) (node (lf 105564995944616) (lf 918828887084433452) (lf 105564995944616) (lf 105564995944616)) (node (lf 52232909840411) (lf 8855446078252865290324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7969687075554907602964) (lf 3162391) (lf 3162391))) (node (node (lf 954862087519248530) (lf 14362001480) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4765294659) (lf 9150548929844295155764) (lf 4765294659) (lf 4765294659)) (node (lf 15906676933) (lf 9372063008604333998182) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 7453205266386399789082) (lf 3162439) (lf 3162439))) (node (node (lf 12013838499) (lf 8264898035527627112476) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 131948912263222) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 7674539163777948139528) (lf 15906676941) (lf 15906676941)) (node (lf 3408249) (lf 7231889380094826070054) (lf 3408249) (lf 3408249))) (node (node (lf 11879653543) (lf 8855491083462813499420) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 117653784674376) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479)) (node (lf 112155286896651) (lf 7969930297422576746566) (lf 112155286896651) (lf 112155286896651))))) (node (node (node (node (lf 1204357) (lf 1053967664244621323) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204834) (lf 864783492264230952) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 103367511432038389123694614) (lf 954875277229064268) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056427) (lf 7969687071156861091852) (lf 2056427) (lf 2056427))) (node (node (lf 253963) (lf 131953475846196) (lf 253963) (lf 253963)) (node (lf 134152566751396) (lf 1116987273641672748) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825364451359) (lf 8412724221582542372950) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211559) (lf 7453367392674450538516) (lf 3211559) (lf 3211559))) (node (node (lf 10470252690) (lf 125358553464916) (lf 10470252690) (lf 10470252690)) (node (lf 55531042054213) (lf 9372062981116543303732) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 1103492970520854566) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408215) (lf 7969930273233320935450) (lf 3408215) (lf 3408215))) (node (node (lf 99517145063587) (lf 8633913981795782049820) (lf 99517145063587) (lf 99517145063587)) (node (lf 130306155323589) (lf 8265096210403906191418) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 7453232278088559411208) (lf 17114718439) (lf 17114718439)) (node (lf 13690830859) (lf 8191264187117543702566) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 954855486019764264) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798001593970114710) (lf 1144026463994593356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 7674611223571009454092) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 17046683702) (lf 1543675923) (lf 1543675923)) (node (lf 8120705077) (lf 837768492777685044) (lf 8120705077) (lf 8120705077)) (node (lf 123709958062288) (lf 1053967664244621402) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211569) (lf 6493992586751244533782) (lf 3211569) (lf 3211569))) (node (node (lf 87971467575436) (lf 15435874394) (lf 87971467575436) (lf 87971467575436)) (node (lf 1026937276495052932) (lf 125351037042742) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136354878750888) (lf 7231754255613330292744) (lf 136354878750888) (lf 136354878750888)) (node (lf 3539301) (lf 7674755349754201849888) (lf 3539301) (lf 3539301))) (node (node (lf 8412526040113556504708) (lf 7896125283639350624284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1827015) (lf 954868680159297600) (lf 1827015) (lf 1827015)) (node (lf 974947) (lf 8781442887394336833544) (lf 974947) (lf 974947)) (node (lf 918826688060915723) (lf 7969903260431649685546) (lf 918826688060915723) (lf 918826688060915723)))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 8486313016404165951532) (lf 35737416605737) (lf 35737416605737)) (node (lf 136904298930389) (lf 8855401042256591503444) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260685) (lf 7674755338759085572108) (lf 3260685) (lf 3260685))) (node (node (lf 10182836931262867980292) (lf 116561118134336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 17114341563) (lf 7896161325630509187124) (lf 17114341563) (lf 17114341563)) (node (lf 15772442819) (lf 9150612004428334268512) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 7674728322658879438870) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454621) (lf 128658296356966) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 1144030862041055286) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234498250) (lf 6493929528659879837704) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3441009) (lf 7674638258362913259556) (lf 3441009) (lf 3441009))) (node (node (lf 26940786663461) (lf 1008892084881145884) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353741) (lf 954875276826345544) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056371) (lf 8191291192222633558024) (lf 2056371) (lf 2056371)) (node (lf 1053941275965161483) (lf 8191291214212866113584) (lf 1053941275965161483) (lf 1053941275965161483)))) (node (node (node (lf 1155085) (lf 126455380754476) (lf 1155085) (lf 1155085)) (node (lf 1080969475564863656) (lf 918828888023990316) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 745549) (lf 8855464092651374805076) (lf 745549) (lf 745549)) (node (lf 3162395) (lf 7674566191972782178324) (lf 3162395) (lf 3162395))) (node (node (lf 10256632915856606773254) (lf 15435874376) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6644359235) (lf 1035926877187555380) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1130496974353940492) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 7453232287984164061210) (lf 3293511) (lf 3293511))) (node (node (lf 15235080355) (lf 9371720694350722990108) (lf 15235080355) (lf 15235080355)) (node (lf 12175328519691862294538) (lf 1035951066443415606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 7305631303900850290696) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 7305703377987562766374) (lf 3187075) (lf 3187075))) (node (node (lf 11342749833) (lf 7822194198753371848744) (lf 11342749833) (lf 11342749833)) (node (lf 12544182333624451366932) (lf 123151745499208) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800631) (lf 8191020978444014092300) (lf 8523800631) (lf 8523800631)) (node (lf 954875276826345483) (lf 8781623065464292442182) (lf 954875276826345483) (lf 954875276826345483))))) (node (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 963862685005971496) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804250415303) (lf 8634031101774372962380) (lf 135804250415303) (lf 135804250415303)) (node (lf 16779215084) (lf 7453205258689818394636) (lf 16779215084) (lf 16779215084))) (node (node (lf 9961448981879765155846) (lf 12885426230) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 3691405351) (lf 8855446056262632734764) (lf 3691405351) (lf 3691405351)) (node (lf 17114603743) (lf 8486529212276024311894) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 7453376399873705295892) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 136353669906516) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 954868679756480566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175128805) (lf 1130514568553513002) (lf 16175128805) (lf 16175128805)) (node (lf 3359067) (lf 7453223284083444187168) (lf 3359067) (lf 3359067))) (node (node (lf 99517413531813) (lf 7822284264148849655836) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062963875027697860) (lf 1035930175722438714) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 202317723713616) (lf 8781397851398063046664) (lf 202317723713616) (lf 202317723713616)) (node (lf 15301640203) (lf 8191327237512327004198) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 9371900844932887904296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882133) (lf 9150593979034708475980) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 7453277316283856453644) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 116560715481146) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138041061416) (lf 8265006135112823734324) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1859683) (lf 1053968763756265562) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 7231871356900223533078) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 17046683738) (lf 2214846487) (lf 2214846487)) (node (lf 56630687883331) (lf 954875276826345526) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 7969624018563054534664) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 6272640672762163413028) (lf 3457383) (lf 3457383))) (node (node (lf 56628540203047) (lf 8486421093999130017820) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712209) (lf 963875879414054976) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7969876220142187741192) (lf 679987) (lf 679987)) (node (lf 810742494416699403) (lf 7305793455477668479024) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 9740205152082650513412) (lf 136350717116456) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91880723694654925561987088) (lf 954857684640120876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354006221012) (lf 1035944469373599828) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244303) (lf 8191327223218675843084) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670547) (lf 125357211287616) (lf 117108525670547) (lf 117108525670547)) (node (lf 2080960) (lf 8486457135990288580660) (lf 2080960) (lf 2080960)) (node (lf 195719848542276) (lf 9371981940512506298464) (lf 195719848542276) (lf 195719848542276)) (node (lf 3350935) (lf 7969885235038023893014) (lf 3350935) (lf 3350935))) (node (node (lf 123158188531868) (lf 131957099724906) (lf 123158188531868) (lf 123158188531868)) (node (lf 48933703852101) (lf 1035945568885194806) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444022773874507946) (lf 7674521149379438624776) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3359091) (lf 7969876235535350530084) (lf 3359091) (lf 3359091))) (node (node (lf 26940786663433) (lf 1080949679992815644) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107603027) (lf 963886874261880904) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 5534689831825006821388) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 105557411676171) (lf 8191246189211708604484) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 81000834017446539126980612) (lf 12080037940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 8265096202707324796972) (lf 3959873587) (lf 3959873587)) (node (lf 794653) (lf 9371981933915436531796) (lf 794653) (lf 794653)) (node (lf 3326235) (lf 7969732111551181389844) (lf 3326235) (lf 3326235))) (node (node (lf 1237138) (lf 17046683720) (lf 1237138) (lf 1237138)) (node (lf 15235326147) (lf 1144013269855060020) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 1103492969447112726) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490121) (lf 7453250302382673575962) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 810733700873879580) (lf 1351717) (lf 1351717)) (node (lf 15772246211) (lf 1144037459110920246) (lf 15772246211) (lf 15772246211)) (node (lf 62129856897071) (lf 6272631650169745866760) (lf 62129856897071) (lf 62129856897071)) (node (lf 3383707) (lf 8191147093527231856678) (lf 3383707) (lf 3383707))) (node (node (lf 32438747504683) (lf 810740297943646248) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307415701) (lf 131948912263240) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114800375) (lf 7305586270103599759372) (lf 17114800375) (lf 17114800375)) (lf 1053954470104891403))))))
set_option maxRecDepth 524288 in
private def p28735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6a2acc6170ab118c630a863088071794201455d8c2e157227ac5e309e910262f28408880b179420244018bca1002203c5e5080d156e30b855a8abf185c2af45578c2e155a14cc5e705310a762f3829ca053179c8145147826644e2350c6a10409451623a80d8a28715bc30f50fda1fa0162727ce590842393a8a0cd4b024e34ea88bc0710172048408744ad895a0d9488b513f89ae008a89ec5650c3d1ac63ad86b0a13302ac84c513b8736187a89cc089201e021a89bc57304811aa63548123024237c2354ce1f024e39d2351c2050d461aa43bc87230d6e196412f807b05c6447a7cbc4a91f2d44d610d90a6a26715cc1cf46a78966056a001c1df000519f6353867c800702ac001512d83ba44b2898c143225f0a8c001512d83c236ba033c03b00cd1c1636f8704a257407c122509f8ca219de3bb8676a0df41bc100909ea253007c00b8336a24f185c30c8218a03f00fc80f404180820192330c3b70a39027e330809ea13b0104036c1f900d9196e027809f009e196c3bb8645213a0162892c59d0799448e2598434a2431bbc3224641809e01d4320910ea23f047c0ac511d8436097a88dc4fb0ec21cea886c2f322194466127906e8e071de438150ab813e42ac07c511780c2435c0a951158af2305203fc02700fd444e32486a4a21f013c179910ea223013c887c35b0685197e32f809e8e131c241e6465f8cbe192402e46658cca027a886c53f06ed442e32d809ea0ff0d6c1e55071a0e2070a817d02f04c91d863bd87610b8134862d982749a37013c0ed802b00b1343e32486b89013172c2ea807300ea343c68f8d1b07620ea420984370976348425488088d3b0b8c13a4003809e000c391869d0382003c002907e8007013c32686750005442611b91078b6609c2842c4a9013e42140a9510585c6440e10d826ea11f005404f908f0c6d440639186a8a1ff107408046f98dbe1be232ec65d013d43f686b814ca1f7192432a50f9a0b2030409d50f78c2e186487746d78ef61b5a353c74d0d4d43d635487230cb143ce11b826ea1e308dc866463d8c7a1c32877c17304311dc63b987708cc7198c04f5095a11a4252816c71b0e561e1a387c77b0e1d1a86350902d04bd43b62fa84910c5143a630b861921d143ae30c82e0a1d3085c873c01d20b1439685382eaa1c709fc1644069807e01a2870c291031d437e0609058a1bb081486dc09f211e1a8a86cc7770d41346e68f83b11a351a663b58698a1af1a14324c76b0c91426602981df21314356028809f215603f236ac77f0da9434e25a81608ca71de432950d1a0d2098a867d0090e5941f62e0907d0e5943360228086a17301cc02981692172081434b90cb8ef21a8a864c2ad16d9431e0299071217143160ab82eaa187014c85c50c1827a048c04f807d0cb61ddc32850bf873242f6023808aa15300ec0434695807600f409c46418df218f604f86410cc918d634a869d0c6a18f432286f721520172379c76b0de542ee34e87230ded42e60b481c2a16f0bcc2098346a16b01940fd4967a0b2007410c49598b3a25644b3858112bd42ce02880270142429207bc03d00c9000e02c800301ed407601f901ca16301ec12f86530ef21ada857c03d00d919c63b58670a15b21742bd8860a15719c43b5865e8d7718f435d50a9800e0d0a853c13320c519be3bb866ea14b0164833c09f20ce1912851c74d0cf91d663ac8626a1430b8c0a6509fa05e097a84ec1d50395426e0a180f6a10704bc84150998052016284bc7770d2919e63bc8678a12b186c30c86170486091c849c16d043118ee07b86710c76424632f809e8ddf1ddc377508f8ef21972846c6190c2a0ba416e508b80e6092417280af21130534843c09f210b419c34050838c320462840c0bf01fd19ce339874d0d3541fe07b80590cde1ddc32246698ef219a283ec77f0ebd41ee30c8617042941e601d8064a0ef18f434e507582ae12ea839c7810e871dec3a150718d3a027c31e86628373186483641b3836600640dc506f82d20702836c0c7023941ae12f9069813e1ad4833c7770cb5419630c861505c1418e0218086a0c305ac0e55037a06e189a82fc16b03991d663c285a10c87190c3ac500b8bd6189c805860ea0bb0104033505b834e0a5a82cc6190239415e1db84b68c2717942298612a0ab05d40bb85dea0a7179430f50518bda183a827c5eb0c511b063bd86c0a09b17e419e8414a09705c401150478bc20f9c2299046a09317dc314504781ce100a822c5e10c251d8e3b185c08e3f1dfc38f504382ae12f238ac77f0e291b0e3b986c2a083169c30f503f803a007c26d503d8ba6171430f503b863a005437487770c6540e631290378b3e1df63be877f0ea540d600b801f066505be0b7816d05a940ce16a903182da084a14bc5e7052d40be34a902d8eee1ad216ac61905a940ae30a861e8deb1bd43a68672a0530a0414b417182de05c42ef50278bfe180c2515025818a0fc2811c5e10bfe184a810c53b0a6a1804309501f83e6019a80ec1f700cd406e2ff86050a6510c61d58430a0330fb41f785dd0b8e0a5c80bc1af033a008a80ac1730421404e3b7872f8ef61cba808c5d50b8e403e2b9861ea01b17742e380e30531402e3b690098efe1df2803c3e907d6008a802c25b0b49400e13f82c6a00305cc0e94fff88820f047fec33d06cd) (ReplayFast.packedGroup 6 0x17202bd06500ae196410d90a707c241dc3269099084633ec88643e1808a196410d8087023e022c853914720ca0f841cd861f0bc633fc8ac80fe884702ac84c8059005a3a5a1f0c1690492070414f90c30bf60e0c8a380ab00a601cc4af84230c8a191c326864f0cd21aec38686b71cc602e401480d70c66036415484c707c209943b0859d0e7613ec23d907e884702ac832909900c233ec731836508463a9a4afcd5d0d6f03fc8ac856f09e60e7a32cc0ab02d209248b2820505c61a9432486b680af42c4832805703f6345442d877712be196410d80ff002e44f404550b18156092410e915c8d6f42c40ac813320ca426467d861e8cb302ac0b4824922ba081473e86a50c924262276c4a502c1108e07f8103019603248ac84230ade177c276839e84c341c432c80a504c234ec80e86b690130bbc1a146b7814a388c8b78809210237c2130c65904c241e46bc4261816641c483c906519e2373c8b9804504c2086c89d808a84c341c483c917302d2092410290cb0d6e33c483290b305c6098430f823d22d545ce8b98d4b2177420485d51739012361a8b3c39b0115454e8a391669abb451c770495fa28e3ae44048e628cb341c40b4824912be357470f821f040a440432c915322d3451c8408eb4a2a7387c35491691ce935760b48053049201cc8a98d3b043e0814880865922e642046ae81430cc545ce69d914122d2352a8a9c0f722a545c634d86cf0579454e80e9152a2df451c7005153827205a48a9916d80e6452c350821f1c4545a6017807a92bf41c44af804322d201946bc516982d201cc853813304361a848a9c2e302b142ee8a38d5c92bf257c6bc91531cea202478f823d1a22344c30f495fa0e241e46a588091b0e42ec678906512be187a85dcd4b1012361c05c90bb043645a48b5c045010e022c678906502ae187c1cd85651b9e25141e388f8a17720246c38cf120ca05a41248073040a1a84352866b0d32070415490bb023e035c01b910d1b7542ee0228cf120ca42ea8b4ccf120ca42ca8b3ccff1a02187a8acc01d01920a640db514785464464339909aa0e341c48ac91468ebf1c6c3af515b8cde426a8acc1e3203a3d12838d0711e4602bc8ad8d9722b202bc09e82e522963d1402291650436459c08f8086a2cf013c8455165849201cc12f86a10d7200148a65163827a048401490fca2c30d941ad8f951f1a0ffc27982f9066d457e8808204a2bb059c0159113840a444c02c515ba0e23c8c057907922b338ac09182e50ecf087c12480730ece001435051578062059c87ac07b21ea08128aac21b22a704d4854514b80e608740b386a0a0e309248388e2b043e02948a5914703aa42bc7418127005e01ec32890d9040a059c8a7c0691e89452e71580a5043e452c7a2914f1d06049c017807b0caa192480e80591b2d453e71580f71b2e029410f914f05c6454a760d15521023b028aac1430eb5454e0138159023e454603d914d0ca9453e01380a5043e092412f86b9229b192402c514b814a087c12480730062059c351514783d2365a8a2cf85221b430430f510b85fe0bf42ef50c1808a08f41ce808aa167187c858c045047a257c045856510f2096c471495f808a08f4045856b0aca257a838d0791b2e07a483c8d971a32345c858907121663d1285dc087217308f430f50b3805202ac02c864d0d76191c33480b9008a346468b82492272047c06b828d21663b0407f801d01920b5416c80451a32345c171825f0c3e086c27881b6a16700a405580590c8e19a405c80d90c8a19dc0a18475022142c668c8d17101241c63bb8e82a0df181c24e86309013092410e80350d1b059c1488205031e1a34352477f89e2187a3bdc69922311de68a281108eef010c8a347738156077c68e909900b23a2401291468ed742ec1a1476980a641ba256c04f09591a8612486a08ecf01bc858476580a641c23b1c0a3218118d602a86348eb701bc8594751891220223a7c075221901fe037807e8e9b093c85c405d809e017202cc04f00b1017e027805e80b7013c02d4061809e0182087c071021d070602981c0841301cc104420580e60812088c0710221044e0388112868701541a1407b80de01ea1b9c07506e50d0602a8340868f01541a3434580aa0d120e3c053038d070e02981c2838b014c0e240fd80a203f207cc05101f103ee02880fa86e301d41b8437580ea0dd203ec06f00f9082e039820a86ef01d41bb420780e6081a39ec7730ec51cc63b9873c8e331dcc38c472b8ee61cc2356c77b0d5918e63b586388d9b1dac366468d8ed61a32335c76b0cd51c063bb910a8c671ddc31946e78eee1c02372c6e70dc91b7637386dc8d8f1b9c36346b38dce1aca394c72b0e511c6e395871a8e271cac38946ff8e561bfa3a3c75b0e8d1cfe3ad873e8dfb1d6c37e47338eb61cca31fc77f0c7d1d063bf87408e731dfc39c46df8dbe1d42392c6df0e491c7636f871c8e1b1b7c38646ed8dbe1bb2391c7230e9d1b4639186d08d231c8c34846cf8e9a1b3a343c74d0d0d18de3bc86368d171de434545c18ed217023afc7670b811c863b285c08c7f1d7c2e044878e42121a00ac63f002918e631c80148c6f18dc00a46338c66005287ec0a9009e43f28a4c04f027a02ac0ef8029024243f288cc0532231426e05d80512135445e09e91168c27180c309429b8bce)) (q (ReplayFast.packedGroup 6 0x48c16280a303aa00c4110915700f6094432b8f990d0e16a434e814c8c4738ac0ea8f71215e3a0c05c812705d209d48a78623014e16cc7c940678412075403342099ee2082483c800f1e4638ac0518ef70246407c7a291570cda03dc7414ecda2aa1a32336c167017200d414884c70cce19b433b8691222e07fc0c74779807607cc3b9c23704e20bdc045472181da03cc06182968413003c7b89079041238aa344c02f0d11188e017822121150826174901f02b23d1408f80310442082404a868d1d0607e48574209844200c40b3807b0ca2436435182088b13102c080430f811609cc17bc56b0c3d0b1680f8f44801f003c78180711f463de412780530ee636bc89691471d9a0b14794813d01520bdc3bc8e3e85ef02a409e8071049e014c17b8fc70e02191402c806122da0d6c7e642f7815204f4038824f00a60bdc7e6916d21490bde054813d00e2093c029916b1d1e1c0405f864500c20d9408084211f9d0bd605f8100858b3e8c8a38ecd02d201c41278053061e02b40508fcd1c7e0ebc7e983ab1f8e13e43a690c304361a5c34f90a721961b7c747820b0b06162405c8029058a18dc1d682f705ea3f442d286230c861c82187c16900e2093c02990711c7e009c02c86450c8e43643298669040a08848408f551d1e02e4093863301b201f417683f307060c3c7e0804d066541c60b4824f00a641c48428fd107760edc7e984f91f8d421603881450cba1c048658645040a016410d8029214e3a3a838c24f0e9a430c10d9077214e19347478fb7805201627d7c6530d051dce0078f790ee607540ec80691ea91dce0078fa31ef2093c83c8e3f00823f0401980f700ca3a3c01f8f550d13088434644c7806a035e14880d6895b442c19b40af81fe015e00b8064801f41c402b81dd1dfe003c793813d05ca131c6d280af1c6a009c09190fc815f014c125807103ba02bc09e82e522623b148a48e89095a3ed484d8688895b02fc2568fb721fe42147dc4689815e1dcc08f814d21fa1a2401686bb1f52097c130c39904c11dce043808904360e6412f8fa90d7200b48a644c78ee63bfc79380af0496077417284c722f23b1409e8123029a1a1433586830ca63bfc7938123015e03fc05a80bf1d1200bc72bc07d090203623b9d0791c69131e09e80af0cea19bc35d868104be053410d811f024642a471a400f80ae003c05280ab1c6a10ae83c8da4801f41c402b8eff21321dcc71a911d028a3ee40ee8da5049644c4762911f03ba369401380590c8e19a43298645212e1bbc12591311d8a131c0e081630026003c0b28f4d1cae3a2405f810121fe102c2158fb71f5e0d741a04e579b4a009c09380d700f60a3410d81b709e213cc1d68e571f523ed41b088f8a23f005c07f511d80a6092c03881dd1b4a1de601390a4898f369401380590c9a1aec323866901fe420405a8e89024e035c14884c71e991dce02b90711dfe426412581dd1b4a44c4762909b0ef205147dc83bb1f76347c68e87730eee44e432286470c9a3a2408f90970cd21aec05c802901ae0a447a684c7038a13e41db8faea163132c2ae44c7851a0aa4156911d098d426e0388053004a010c022804700b23a247a68fa90c8e02e40b282910cd21a2c31b80db0622064a3bccd1f1a3a1dcc3bb91390c8a191c744811f0cee19a405c80290ef1426602b8eff20f238d40328025007a00fc7448f4d0172049c111908b85221a8603d80d70cab19ac32a41258546426c33981c480af41c40b4824b024a087c10286a50d320294039805703ba1a8488c82e305ca0a8c7778eb1210239ac017911f22e5049683880571c260494845813f1d6242040ee8169015e01cc17286a10436452c7798045029217ea845c0af03ba0b940b480730d42086c8458d6d213245f47355099815e092c02990672131422e0ee8169015e01cc17286a10436014c84590a8824b015c7098d091a163bbc3bb81248d6f1a94151877a824b015c709907103ba41e46b690b11de601140b4824b1cd64264322909721b2446410282a304363ac404586b71a12342c89d4057a0e2015c09e812522f545f60218053010e422e08f908aa2e345c488c469b8d9e1a6a8bdc053211519c633891798546426a8abc22122ad45de13e82c6a2eb0e3403e5173843e43d2838cef720e23dc28b6c24f02d2014c012802d1f820e6404590dd843643728b5c02922c60b8c8b545ad8b5a187a8b5c0ad049e45ac02c515f8436457a8b5d07f0c8945a60108334a2cb05c40da515d8bc2187a384c7010e11456636e85c0a22700740db50b381ba065c0114e578aba132c26c81b680af41c40ee80568cb3407471142618436022a02bd07102d2092413080ab00ae196470f821f004e444a727c05900c2009c8b78e57017e0d941ad8e4f020141fe0b490d91abb082c351c2c305b1196602b826120e219640b486a31a2b42048b7465984c2015c32c46a381560924039821f004e1a8a32cd0710cb2257e09c81588cb302ac0b4824900e60b8c350916d0436087c6f8916f213203fc32280170192456484b82990382131c15684f109d6157444a405780ae41c48b486588cfb043c33e820a8cb3015c13090b11e3e01148388169049239d484c864521b2081410d85fb826a021a263c0ff003a06dc0d8852f09e213ac2ae896080af098402b9070884705c40db43e18c92) (ReplayFast.packedGroup 6 0x7ce127909720fe430c1748eef02823c4c1dd815f876e3c5427c8f0882173424832810b0c8a1a0468d8ef3061e43c4777811f029a0b8c0fa90f28217093c03980530e01041e0f0815f028a04f41278169020e042c70f8f39004e0164322909721b2430c10582c305c218bc79d84f9076e3cca085c10702be051412782e920fe191402c80270052396c6f883ad1c9d041e0af814520ca093c083810b05d241fc32280610cba0eb41db81f306b616ac8798f608cbb3da4693830e8b570d6c0fa8f69076e3d820f9cf671a4a0c3a085c145027a093c79c83bb075a0edc79d8f371e6613e41ad86352185041e0a2813d049e05a468d86450c8e436483f866904160ba416181070216345c79c82e1098e128417a8e7482bf07840f98169049e057c102821b00e6014c833906500b216ac0138cf903ea09c432bc5af0c3d16ae68d8059004e388a0f9c1f3049e014c039906703c2346c8328059004a16ac32b8237011609c42b5861f0bce178c0d94657849e05a403980531e3e357408f866322be021a2d5c1f51e3e357408f86a304ce021a0f9c2e90d45057e127807300a6436a087c5650ab9035e033800f01ae35b40af810f1d6207cc2d587728ca3165431845ab849e0ba477781411e2607e41dd83b71e2a3c2427c874d2186086c34f85ab04e107ce351824f02d2014c1748eef03e642bc7358d5d023e04a432b8e1283e70ba4777824f02d201cc02981f31de6357408f865d0cae432c70982210409043e087815f83b2188a087c24f02d2057c09f81471dde3c4c174810f0d2e1a7c86586df04160814161821b05ba09cc310862f0b36161478a415f82be1a8c17182e91dde0534151877b0d09057e351811f02be384c1748eef02520a8c3288e6a82bf093c0b490a904361adc102410f8546446206bc10f02be35e409e80d71a76048c6ae40d7827a093c0b4807300a6357486e80d682bf043c1278cf120ca0ba410486711a76455c6c3815f021e093c10486711a76455c6c382e903ea09bc13a82390b52156c42d467185d233c4832824f061e361c0ec86a3028a37441dd83b71ba6371427c874d2186086c34f82730b571b7c2cd8582821f093c087869d0b5619c48ab901f1e3e04f46ae8f1e8ce301dc84086a88b571a7412785ab22ae33fc0ea8d17049e05a403980530e02197434090cb040a086c338826f21423ad267fd01f228e3ae22d5c07702461aa475a803d0b551a7612782e902b2058408f82df22ae407c24f86a3028a3da2087c69d19fe1a746808e1f027a043c6ae4d138ac2162c2ad4d01849e05a403980531a020754689813d0cae198c04f811f22021a1c0a69105040934061278d01027a051479c83bb076e3cec79984f90e9a430c10d869f0dbe160c2cd81f904e13406127816900a6195c840813499ff33fc8b781d9203e388a67fcd171a3219c467f8d010ef238aa689cd111a261de40ec8f1e8ce3093c03980530ce24242715c1d91d71346668b8d19228e3ad46aec24f00e6014c35182e32111346606b823b22a5345e09e81431d691a7634e82e90ee70b6407f80c905a91a8e127816900e6014c33191011ab91a76174908d049e063c08f869d1c0233fc099830f1cc63ae405c84c720fe199a34ec2e9049e05a40a180bb0cdb1a8c33e465780e643748544651807a188c127816904420814352869909da4462311d01f1de516ae8a384ed83aa018a087c0f70d51035e08f90a9010e35e402181211a95019e0078ef71ee2019c6cb80d71c56195c0878f2309da16ac1288f99027a0284013869d0c8e192c329868700fa11f40a745ab9ee2003c77b80671b2e035c71580a1021e3c8c09e804f00e2419c276813d0cae0284013804f00e201640ea826f043601ec380865089db04f432b80a1004e013c03882e321fa05340ea86830d0e194c03d821b013e09447cc81ff8b5209c2087c00f1dee3dc40338d9701ae38ac32b80a1004e0ba408781ff04a23e6434e86470c9e194c386807b043608841398f450b3616ac7c9862309da0f420ffc00f1ee2019c06b8e2b021e0ba477b8d970cae028401391571e8a19b4323865300f6086c13781d51d823bda087c2e91dee365c32b80a1004e3a0c05c81ff013a09447cc810f0d3b01640ea85a904e907fe77b8d971d0602e432b80a1004e07fc32386530cd2395a0ffc6570142455c7a282e9004e19b2087c6450c8e19dc329810f03fe01ea336cd191a2e01640afc1d502bd195e08f8123031e3c8a319c5b10c3d188e024836122c23e120afc26f01b708e430f40d780ce365c68c8d17001e035c0ea81e71e8a01143b940d7801e019c6cb8ef71a323dc468b80d71e46036c0af802b005a45147a2415f815204f4027807100b2192c324868702be053a188c6a3021d057e84882511f320ebc1dd8f971f25036e08f81211d06010c043823b1a32345c30f40d7801e019c6cb8d191ee23bdc68b831105d20c3c7a2802b01ae02540568f9307563e3406d81331d061a3410d85b304e5036e0158167009e057c25a8f9506ba017c32280db21b23a0c89a8204861f0ba40228237061d035e02c86470cd205640998e830172035a188c00f0413047c0c7c2e902b1036e323868b0cd2191403880b9052218cc0c7819301b6086c1888208858b08ec30f4209810e011c7c24067801e3dc410480671c563bdc3118f23027a))) (q (q (ReplayFast.packedGroup 6 0x3c261518d949e0b09c41754ef788b64112779c45519f510ce1f3849d0c0e10ca777c7330d893b3622887069d8b39c40918de49d83130c2704eb9898608041b785469d6b009c02c4eb18a06177a754c201059a150c74fc7470db53a5e013805b21f601fa749c12902423852747c73d0f053a260b981cc947715a430f4a2b82d607ac0e64a1d947628ac18a8a1c82f305e40bd85de9d0f177c0bd82d49d0705ac0f681cc9cfb0bcc27c83468933129c24c4e6b8be6189a26cc45107ce1362731c4c309c9396e1c383851bd9395e2d08e4f8c861dd2720ce8f1d2614fc74340158e0a0052715c3b90c610b161ad82c50689388e1b283611db1374e02480f09ba3033408e4dc580a242aa6d2c04d0045361e0e6801900c535e62ce82649adb031c0804d5d85a60b626a5c2d30421349e11d808a9a4b021409d4d21875a12f268ec4c109c1346639c872c81e7030408d40ef81e6005c0774d178af6189a68ac5610c3d34462008d098b9e4112680c4df0d1b1cac3a2438f82fe0a5a19cc6590d1a0e3a198c33100360ce267fc5db09e933ee301904488e312542384cf9835a0a6a678c6170c3d257e140829a8ef70a0414c47798652101a3b9c1a705391c1e1f384028deb1d0435546b7865213d2354c5e70c3d15162bd85448d3b132c2ab468d8e821c1a263c5e7098d1a2613682ea8d0f178c8a14683899e1334011468181ce0a6a33ec25b045119e61f184708cef1acc11546718c2a44f2336c26b05d519ae10685588cd3178c30f466784d616d232ec27d0599196603a807309d918de073829c8c471dc43a244ed8986151a26cc0e70805131e2b3861e874b0b4c170439980a61bdc37990772122002c0e1414d80ea1c0203dc14d1f5e01ea188c04701110c3e05680a101563902181c343058b448402e426180a2104c85b86f501f9082e2688556831f063c7e583631f7d063e1ab835d1f89057e06380fe82a315cc1d2410b83ea441a083c0c1025a046a06bc1b3036a0a0c14c40b1849e05a487a40938ac642c2048c5c30c3d019e26c913e8077136c2ef403586060c042ef400f801e035c01a803b1b4a02a405680a11e4e3ed471a8d1f1a3a0ba42d982c504e500ee01a80d7001e019c79380b11f6a028c71a8d1d0076082468f861e80db4564163406781ee035c01a80671c6a3bfc049800f1d12049c174810b0172041c33386770621019e07b800f006a3a2401d8d1f1a3a187c80f823b1e9a0a7404582910aca225201ac0d7012a019c007803520ca02a405680a100da34247778f0f1c2602447358043098d02460f0802905d20eac83f8f090c8a017c1ab835d1e0a3c442d98399096a0f62036c0d7006a02840548093012a019c007806d1c3e02440f08d14812337c405c82e902d2057c0c7406d81ae00d405680a920ca003c036804302a234442638f3680db035c01a8067001e078405680a902d2024404a805300da39d479b80b900520ebc1d58f3b1e6613e4861874d0d2e086c31b82ef217e3cb2036c0ad02d2024c04a82e920fe191403680b902b2057e08f866c80db419467d8ea5061e0eac73e8e9f00560ebc02f8ea906ae13e474b874d008e098201ac0d7012a019c007806d1ada00d470980a701463c3c77782e902be082c07b8e6a806b3424685803b006a054477780b1098e3c3a01ac03b012a39ac31184ed1a1634243bc8ef31cd600d404a8ecc8c47342c68487791de600d417481d90d1a086c0fc826e84171a24311406d81ae019c007806d041603dc69d80a70146373c6bc82e902be01b407b90ba8b570f9c200420b80da082c6789065008605446bc80b11b9e131e30f82098476459a0a8c133031d01b60b48093012a01b40a88d4b228234ec05c80a30cfa35e416181f385d20b620afc1d51a410546049809502be1aa40f980b90412407c26380a31c46041c33386690cee41fc341811105c611cc0a844c79c3e1a2478f42098412028c0ec86588413076480e8f1e82bf0ba44af406d812602540368d4b017208240af8d790162373c26383af075a0eac6e98dd11b8a13e486186970cf211a408844c783aa07648848d86841333c483282e9061e361c83f86670412041a036c03b00d9082e021806483e739d40518df082bf352c0908d7881af019c00780d71dfe057c0f081f31d12082c71a802700b21914337917921023b12215c58f0c61082e21581f31d12078477f8d1f1a3a082c0998f27098e346c02c8f4d005a44347d444c7827a01c4029864b0c921a1c0a7909104a63eec1d783bb1f6a12a47dc442b9dfe047c1058e350246063c793420b83c23bfc68f8d1d21360b1404341f383c23bfc05c802900b2191c329866903e603641058e35090201f2105ceff03c200a402c86470cd207cc0838f4d0c9201c468f8d1d00a608dc1878f27027a458c84882e304a609cc16f858f1f7507ce0f0802900b2191c345811f024e38d484d90f1010e3d3410d816521c1057e06b800f1b4a10ac0fc815f04de09d42b6912a82bf3bfc71a81f905c60ba4793813d02460534342866b215e407c74481071e99042e80f8f4c820f02e426340d780ce003c06b81070216384c0f08027049e05a402c8645212e4364861820b058641fc17082e305d23bbc0f981411e2618bc0af41f3804e04ac87e410b83c2041c6849065021607cc3228d1b00b23bcc016910d1e09) (ReplayFast.packedGroup 6 0x45ce1f68022a2df1d043a9516d9576455e1588aa8957f455c55f516b85622ab2334c6190cd1459e3c38624885f180c21751618c0a14728afc2b7178d45662be900aa2af0ac455751558eaa167a8a9c3c70b3d3fe624a8ff8a2a317cc2be8624a29f11cc56d51499a3a16840eb84fca28b45146404ff9867a3fe28a2c57d18f5450e2bd858119b931f62bd858118f945062468491189944fe06a883ea2770fbc2ef512f8bfe10aa2a3c4c30a8e3d32884c091085543de0268336a1870f5485bc3b50b69151e3468546a16715e463f509b867a13ea7d8c73d0e8a151a7d5c57b20151d1e3a387850c4d338e1568b7496f3338c1568b789f471b741664f298c4641426bcc76f0c1d2fce1568b508877111c224843b17e53436223843b11dd342e44c8d0791060ac443f4d058be22aca681c44708922b321e5c0ad07951fe60d290b28feb17cc84d47778c361dda3eec1e1225d1d9e0598d78829f02a40a742c5815a0b12130c14704c11d4605287668007092c0014641815a1902089c145022511c61f1847081eb03d43a847d980aa42da3ebc04d22111f560178fa280ff028403f474980e201d468583b11a0e01cc68290f71a060ed468685d30b961d2234ec5630d391f4e28390c28fa311cc23e87f88f9f013419a43398ad215ac2cd83390ff91f367d88fab06ae369a3e4c045036d1efe17d84068ebb13e47dd438b8cb2062c1c5465d80e201cc32e474989f214743d0422b831608aa33bc4570fea0c6c3f8438b8cee1d2219cc33900de01cc40087c10ac2062c3ff822b0dea196219cc56d0ae62002165c25505d508a622b9044844f1f3411487d9044e01d403782cb0f9e0f0c1c587cb04b61efc2b885670faa1f5c18a83388717089c12a82cb0f9e12143d5838b218a1f4a165c38b0fa61f3411487d90ade15943ea87d70cb2130c3a287430ee21cac3aa84df1e9a0c2c3e882cb0fba15ec2cf835f1e6e1f6c22b8d10859715bc3ea85650fae19643a486dd044e08a43ec85730f7e096c3e5807100e60b2a1c5c7cd04521f64113807100e60f1c23e87cf0ade15cc2b287d50f7e1f5c12d86590f961d243a186dd0eaa167c2bd87dd05970b5c16587c8845315843eb85690faa19643a2872b098615ac8a187ce844f01bc03982270fb215b42b085690f7e1f5c3ea86590e921acc1144227844e1d743eb8f290f420e2c32c85230fa90e2e3a187550e921acc3a2872b0eba1f5c037807304521efc2b885730faa1f3c261838b09bd3ca63ae87d700ea15e489d8f288ebb159c3df806f00e608a42b287cf0d661d742d283c30f99089e3d882270fae159c2b18565227e1efc3ea87cf0d5e061c395914109cd089e8a287490d66452411387a0a29b15ec2d05149a28a1d0c3aa85790b41089e8a287450e56089c3df85710ae61f543e784c32287137c8a0c3150f99089e8a087db0f6201bc0398227030e450a8a2d1410fb601d479486590f42450e29087d4a2831ec415987c6a27f01bc039913e87170e2c2d2513f8ace158c3df87d5030e089a89dc7430eaa168289cc2a3226907ae0f590609f7700147dd513582ca07640e049b988ea120c24089b899df17e42f785f519dd445688a913188ea44ae2408904a22b244c23c882c9823304488a8c12982315f42bd8c10a2430b541179032a23f234c15b8884a23b0c6c18b8a1aa1c3009c870511789ce44363ab85a0a21307d411784f3220f05b40da51058bbe442c880c4d5004543fe45b889b055a25a204ec2f1070a0dc203dc09d012a048c110803100f543d616a82e0a1e705cc10950e18142454286ec0cf0239436e0548058a1b309bc83f8274a18717342e285d30bb207bc82a81cc8d171a2c34b508f808e021a05dc0710176050c8474fb589f23ed22e3c5c70b8610da85fc3531bad42ee1f885de81f3051c20980f89f4704a4051807c806f00dc7d140d9805e028c06c50b18bb2101a6bdc46308c20f9c2034d779aea35ec1a98d76a1570d4c6af50a19c9e167a84fc63d079d400e1009002a13715f427d50998afa39aa845c5d1086d422612790c2a10b0d546d6507f8ada187a797cdcf071234f2795cf2b06b63cba838c63f0ed91d8e03887628b7f130426f40d9825203622dcc5bf0b7210523bcc3e70ef1419e2f586248e2f15cc04283a68cab062c27340d980fa195406c43038e5e1c5a002c013000a0c0a7e9c3dd20993f462f0902a9f9f0d6c1b08e949a8f35241a98d468ce7075c0ed8db281fb071c33980fc9f9b15c40d68cff99fe0a5a7e3c56f0d511d7e2fc875f20993f060fc806a9f7718d40e1417d8bb217740be4fa3814e0514093846f22ea427c7d14fb982ca3ed612981c29f5f100407843cb87960f861f0870a9f5305cc11882130ac209c27d1c0b9024e04427ccd0550395044e23781129f2f01440a386629f2b0fb47c9c3070bbd3e360618019050603aa7c2c5e7201d3e0609b813b01820472219c4511d9a42042194f71912220d47b4c0d5122d3d9e432807910453d8630c861e9eab18143184f4d862e3cee26184de9e73150483986249e6f17ac3074f33826e04d4021808a9a0315ec2618d010a813cb614280e105353ca62bc84c50a813c9e0c3825704593c8e069829c9e3f15c430f47578e561d5a78ac53f1f013c4e7c382a31dad3c4631882e09e1f3c3c70183851bf93c3e1c383891dad)) (q (ReplayFast.packedGroup 6 0xa1c8824c3b867a1fd2607c3c70be615f4248903896a30bec1c04b0f876a18c2586c477187528fe8ea8bc692fb15bc7b047bf81fe10da3afcfe71fe20d5c6eb442f88fe47120d8c1b10f7e10bc22b83a9096d10be0d887bf159e0e0418282fb08020ed4295843907621494217912f06da1d7c60f8b51161a11dc6558c8d147e2fda3afc97d0ebe303c58791db196a11dc6214c0f980a325c6688ff919511d7e65e8ca119d6303c5c38cd909160f8c262827b0ebd2d4623e8473184e2f6451f8c2e961f12348c54b0d985230e451f8bda92fb2c3c5808b0d12fa2baa217c453085d25f624891da8f7f06c42f2861912fa0ea425d8acf0702008400f801b060a0bec63d87bf080e04b430f856d1cd60b7c2e8842a92fb25f45a88c3f996211dc2398c3e996332c423e8c348b7b16f41494c75997611cc66b49e9a3322f2a4c0c981196211e44f4498188e611fc4f0497d8362186463a8b5107020ea4010830505f6260421585d105ae2b4c25d897d080e04b4735856d22112b4e5698f4388e63ca623e890495a72b4c23b8af293032d441c08307060a006c00f8021076a0ea463a83b103620db416f8c7b1302463c21c889b1e522bdc8af860908c12bde581847315ed2c2e57f8473161539ae10982d498ff2bd42398b00930331fc4c0847915e531fe239847f12fd31d60d88c25159e0e041d48021003e006c1828c7518f741d43df4c75855a310645484731155307e60f847308fa30da612c2b7055a227a60fcc4108ee32ca5f9c47308fa2eca4d1d0130c1d26864d0847313452d460d88acf8bca1b0e2b58f6089cb1b0c39582930d1a139251fc5f5098616048d7833d0e8a1cc427d4a3d855a228a4e5c6090bbd25f61d4815909751a3618580d3080d199e0268049080d06c64be83810cce1a342b481b08d1b1a344e58c1f0cce2a04570838105f6006c0108c75036e062c51f8c830a4a2d4463d81d30a622fa451e83151e8528fe4e5868d17e62b82333c68d13960ed41d48ae10ada199c8da49cb939625f62b591ad12f9272e4be868d06da0e041d483b5225e008400d85250a56453c4e581b7159e44bc1da83a913960e0417d852b0a4a00840e98531147e309460ecc5f08ee3072612c36d1cd528fe63c8c25150e2d5c5f68c7f147e0c540c58f43837a3d0a735c581235e41cc735514f92fa44bc16f4acf95ce2b745678adf158646bc861c315231125f68ab868d12fa15ac8a790c323be15ac861868d055a478e5a484731695478653e847314fd453e4be856b22ae1a3456c90c3229d25f68ab868d23c60ea44be82ad23672cfc23b8b48a3370f8c53d497d95b246cc4be9075229d272e2b686669393272423984791395272662d847f1391455e3469157233645fc5de4bb188ee2ec28cdc68d22ae47848cd51e398ca308e23b8c22a3c30adc8ab51df98ca11cc63851578d1a2b9455d868d22ad3ca679491aea3bb2b6423b8acea3b746bc83991d8a3ab0aa45b6513188ea331a346c68d05ae44bc89851d18ad64572898c68d226211d42408b4117660ac461a51c98ada3d82334c5690cd1275e24189d6a26315ac30c91088d1b1a342b59130a2fb11d42408c2ca2bf147429381ca8d1b46b4241868d22fa0ea423a8af9198e277483a915ea38b11cc4ee517d8d1a2f0e23a847b1959275e23a847b13ad1a368d6868c93731e048ec468d8cd247241d48483238a47441b689b9097612dc21c90b722fa11d45e18a971976278434681570b0209bc2938cc297873cdc3b7872f056e47540ab8bc2a3ab430c4d04bc3975e3d345e1517d88ea333c8be89e2937311d424089b9097630d40ab91d4a3a3472424191cd07ae12ec23a8afd12fe055c8b58abca39b11d48e851c5a39247148ed91dd07ae12dc1da84390cce16d41348475239a3cdc3b7872f056e2f0c50c84c3031213828eec3a9076a199c23a848123aa472a8edd1c52392120c23a848115ea2bf44bf8ad1010a0f5c1d384b7061610e48d1d1a31e7547168e48483238a11d42408ccf13c630dc1eb84bb22fb055c8be51d98b0217cc31251d5856e2eca8e4d1c9239e11d48ea51d7855a29928eac47b055a2d9a8e9c2ad14c547462408ad0a39f11ec23a8cb0a39b2f2c15a8a46a397120461a51c988ea11ec5794c2b88ea120423d8c2aa38f11d423d8cb2a38b11d457f50c387ae12ec17490c2a3870ac453649c589022712346c4c3031615043468ec0a38313142c0909aa37f113456151bd84da16d28ddc3d7097546e61eb84b6a36f17fc31851b596a20aa45dd51b3890a2b3a4cec481133946c61568b569f270c147c941b18042006c0d851af898a16042a051ad8bc23d824ddc27b052506c618382fb09ea14b40d849b5937646b44da847d139546b623f8485183126ee240847b090626ea8d5c0450111274e4e984851845267e5d88485133d46a68cd8bbca30346048b651a79dde0a4a8d2c4df2347404c79b51a1860e136a8cfc3bf096d42de1d490b6a33b1604735519b85522d528ccc2a916e1465e30a86070bbd4656300851ca327182428e51918bca40aa8c7d0070802100c17d80df00453fe62c08ff8a31b183c79b85ef0be22d923dfc02301d61efa8c5c491191d46263a2872b1e75461e0ab8f80a30b007c00d80f0a307047409c5181856e45fe1568b1ea2fb0adc5e6517b855a2c8a8bac267048d) (ReplayFast.packedGroup 6 0x47a477b4161883205848029143a212223a802c0e722ad05862f085ff24460a2414081609687450c9018ce6961715ec3a344198832184c92644198cd248c42398939083248f423990051246186458591d11e852c2e24884731616298c5b7818b20e62d0a585c4731616062c4384b0b8922130c2398b0b0f062d0c49d4b0b84f62c2c8a0c3db09c9401620c923d08f6186460b91e323c245048e885f7031649146054b0b84f617f439e44ab88f6321220cc4190c322c2c25591e7200a47448e2500588e62be457d8b430af61e143219153158d12ae2558281242e0a5c14c8131025a05fc07382eb04aa11cc9239005182d491e23d8c60961710645858419248d3a3e13d8e8ea4931bfc39a4e8f9d1e30aa922c57b23ab1894839d0cf1d81401630c91d11276130c2bd90730c5648043c085a30e5e1d0c1df9004a0e711ec8a050059cc61504185836d074112ae2398f29248a18648e884ab08e624ea255c47310e2492492784ab08f6475430184190bc2244c1f3845320e61c1c06f80e506160c8c621924b2009493e2559047249b11cc23d8912a49348f42558473178e15ec9249073175e0c2c8a9924b8eae3cea924c47b176d12ae25592458cd248c62398934968743b4648857b0c551b9603b830b06da48c2255c4ab08e621c2255d23d0c3247445a18473127611cc491924104b611cc2fa924523aa15ec31287850f12190c37285a309560b9a922c281248a47a464b524584b615ec90086250b461e2425586e5248948fe246849119252d0e30c91d1168648fc23d8473176e2f1c92487810e5e47ac55e818b1d8149265df8bc70bea15ec312523d883248f2923c28108f611cc8f48c66a48b096c173524388f6478a53ec47308f629f2920c48d0922248a91fc47317912d0e2468b42a47b11cc49f47478e8e48e28afd15f05520ad4422523b87f60ff468852398986150a743c6191d0e39aa20cc2d70831302e23d8c0aa01b11ec806523788f611cc5f05233830e210a20cc419245e11cc916522f88e6236a20cc419231f11cc4464419a3d61064681c47b245d10666818f430bc217fc1408419052e0a64822813108b648cc25091b6a01b11cc62e441988f63d0c2f08f610ad624747a185e11ec215ac33485350bfe40348db90450502178430c845b08320a5c14c85df02e2038c269918ea01b3d0c2f08f610ad619a430c891b0a6a0a0468185ff0aee0ed428185df208a178422d921b052e0a64806833702fe04c41d083bf0b3e1d543978ec1122d48d62398c5ea4670ed43fc83af24360bfc1d05231877e0e82681d2171a060a240b0c161244148be2398ad89def17fc77b522d855222a2915c2a9114948a665b8a93198a139c39586ae9a07340c735522780420fc28ead1d515f1489688583349ff33fe456c4b4785522d1a911c6191cd60b5400e802107e205e27f1c3131fca3f8c1c38e4aa44304d409b921f808603c2909d21311d9485690a88f28dc7190c371521d8566227a535c25d14d5486e1f691969c9f393c2d2521986da0c2c1cf5217850240cc8145215887a2492909c44112212bce069829895b72b6c23a8af2a42312448a8520f98c6096c53e520d9832482e02381389ff33fe45db520988e611ec633500584b640142d083c71821481e12d85a09a07006400e8d02a40b1ce43a952038af2337a334c66912fa305a900c753201218aa370c7550ea61d0c80486e0985715ec2fb8624982f30ac60b4c5b8d12282a60cc08b02710cce00c80210665305e60c847d08e6305a60ccc1908ee316a8ffc473176d47f65eb847d17c547ee22588f2a0e317b4262907120a146fe1568b2e96fb2df42238b3c9a0b183c79b8d04941b0ab45064431a10210c2681c0f122ad2b366818acd1612111c5724d03a3f6340c8df51fb9592112c56d51f99696112c59a511fa23e23f28fbc4751781342e5f98d0a98e30f1c4424c0b88e6318a21dcc0b087646bc48f4c0b98e2326c6054c71989e31c48fac44517c5326e21f844b17e1302e605843d193547ce1568864a3e317ac2f885ed171147be1d983b5236d47b626285790a852aae2f885ef155519a633491eb850247a60738298a3cf479c57f848b15e119a64be866915a5479e248848d15d142861e190a0a3cb349c17551db88c210028e2c47d08e62b428d7c443089a23ba8ccc3e7232d463e1438023022b0454735518b91e611144924287850e0a24011515f913e0aac424514f8be217bc5904bf399622fca3dfc3b10f7d32c61718c25055222d25f9cc2511cd19a63348cb105ae25f45f982a9229d455e0b08134a29f11f42398b40a21344244554cb192fa19a416b8cb122130aa446e4c3fa21224ca51dc5e3147530f615688b08cd319a44be8f429853096c5df4b4389222efa334c6691685307e2b4915c968725f460f4669926619a488283290c3230fc586c4ef22b919a658691050cd225f461e857b08ee30fc8398c29092a17d41f186250f062d0c13d873d098a148461c4c3d88ee30f2884c477120d419e2bd876f0eda1d0c804854508ce419a882c2ad11552c36656897d161941ce1f3845308013fe61548b4899770ab45b94cb196ce11dc5a14ca18af617d431346e18af615042db86268d5f096c35786e1045a01dc09d814905cd31ee64b8c7a92fb178c4be4c9788f611cc6304c7b978631b2621c6190046)))) (q (q (q (ReplayFast.packedGroup 6 0xe8c1d981b087bf05841ef83f50b7324e423a891a890f332423a8c8487eb18648e8848707ea11d448e81570af61b84165c2cb0b410fd630c91d112260fd454a8c9316de17d41ee8bb9157e2bea1fac1570af60fd47a6872d0e5e40243aa859f077e18ac244907487eb2ccc5f78a730bee16e4563818b07e916e62bd82eb052e09540bf923c890f121c23a8920890f2dcc6018c951532319c2fe83171e9a0f7439a8bb90e262bfc57983f687bf18648e8848708ea0f7c5dd8c851502320462a849507c616e4312817f03160a5c570462598aa17d4540825b0c521e043c187850e5e1c6432184e7082a0d4c2d245b988ea2fa21efc4750c32474449083df1506315c24a85b920e605fc0c5829715c516e662b85f50c510f7e26184750af61abc37085a10b3e2a4c1ef8a7b0bea125431287810f061cbc3b087191e760d4c2dc4a939512096c5da46e18af6480423386e0951315ec2fa84950c4a48043c090730b421c463a191c48d5f11d45d68bdf14e217d424a8c4f02fe062c14b8ac2890f18648e8848719222a4c5e38c6107ba2ff418b86af01a60fdc388873309ce19540bf829715f11abe549922902fe062c14d8af8890f1abc0b08487151218648e8893a951315ec4788f4d0e5a1cbc80487550b42189c2fa8c291511121e30c91d10706129408f8487176e318c373920f0af62f842d087550dc21cbc79d830d06e11abe30c91d1192a332454c8c67179a33341ee8c03062e3d3439a872b0e260fdc06986af03160a6457f4c7587a612f2611c16102ae485c9104bb98986062c13d8ef6957f055c14b82eb0cd307d41384115822a0c1226dc4db08ea308a26dd1cb18c90c16182847508ee2402182d12b1225045608a82d7127a11d45de8a6516a904560b081150bc217fc91183050bc217fc30c85df0bc2058430c86691772136c00c8337157d0f7e1ef919a977305845a5c49f1603165c3184669a2160c1c3344abfa3de19a2182c6190b9e0fc488583050cd30f4c1d0812f093e12ea0b0ca8f0cd22afc0b08cd716962a3c3348abf02c2335c58091e9151e2afc33486bf18d12d2e1408b0199c62c0255fcb4b05022afc547866916f12d2e547866908e62da455f8a8f0cd22d2c1568c7e969747a45a54b79915a0ab44484b4b951e19a48064b0588f62ee255fca8f02c219a463a4a8f82c22a3c1409101157e2de45824abfa2022a3c13c85dd16962afc21c84030802034c185915724ae21ca55fd157157e3a3c88091d703160ab45bf85eb1941455e8808a8f0502223a55fcabf1d1e44048824abf951e0a048808e8f05ae2afa747c161220225225a5ce8f2202455c1568b671695455e8808a8f05022b6a880d10123f630f49275101951e09e42ee924f220247ec8ab91f308721134201840101a60c2c43492578316469c73151f385ae47cc239925724a717ac9295157a3f6455c927520393fa1a2457147bf87661efa8fdca8f0502463a880d24f151e0a0423991f6961311cc49e4a8fa2022c245479104a2032a3c0b08948993718242ef8c7389a64402627c57b04b608b43124b09951e223c8f48a8f128a2c245478ada96132c246398a8f022a186492e8c4f052e05fc8fa88551d821cb4804919d23f6326a8fac2b31155326e2f38c6b2406492a627cc9b23ea313a92ecb0918e617ac92152558be2490a639ca8f18e647a44474c8d8646101a639ca8f191a31ca584ca8f02c24954584525b809a0cd492cc021036949568f48e8e951f11cc547525193ee1a2454150c9830e3282547d24f151e11344784a8f951e493c8648a8f24a20b5c927925524af2a645b985f124a52a3e547888ca4ab17ac8e9925383163282928d24f151e47da5f9cbf31131493e239816112792a3e8f4847b151d49362f785f116b1492e0cb81a50045482650c82b114152a3e48d8a8f1d1e482448988a5091a0acc427829702fe40cc14c8ec1025a1cb4344900918562472923d005163d284e50182ad142548266469208a4870e3c65051ff84f617dc39e4e8f9d1e47fa91ec22d0c4d0e9e2b583a6a46311d454b520387da134c4e551ff82c2477a8fbd17b056e45aa8bdd17b157947864f48afca3ab2dbc3618b40a38f128431851c5843a48e261acccb0d8630d28c4ca5f055a29428abc2ad2485454e1588bbaa287462491c5013914a401615888d696cf11d45b34c8d85ae32321fac27b07e9328630790131d8132366468ca1200a47dc23a82b116cd40166508e8f82c2473a650cc8d122932761588b48991b11ec547c16123fe2294532c2b1123d10662fb85fd19390586334841902c2250235fc4751951058620c894502c2106430986be8dcb32bc23a8c6e8d7f2a3c4994161883230fc0b082d70986106430c91d114ca252c49986bf0dca295235fc419124a10640b0861923a20b5c4a589330bea125435f818b23aa15ec4a346bf8832299444743f589860f7431f872d0d7e398c1fa829294cb18648e8816105ae10641409217052e0a640bf80e7025a0bac12a8c7314ca2a3e23a891494cb2a3c6468a65195d31ce8e38c72951712544924115803a0452532c57b04591b965458a9f19422992116c4c30f021e1439786ad0e86190c731822d0a821b942d14ca18bea0f8c24a8e8e991b32346578ca1196529fe547847514fd058616f841902c2450a77bc63f0e5a3b020b0c16105a2) (ReplayFast.packedGroup 6 0xa0c0114aff87c612548264afd96fa2d52579c88d092a222a577c3c31ff92a2e9208a8b12652ba6686921295cb24fc570c48b12612b664738ad5916a0abc42f4ab385620aec42240c3818603142ef4a0395660acc5014abf8bc633c255dc5ed19492aae2b38cf09513248447f843d1261045603b811502c210e45444aa588ea21c254bcec10e5a2a068048d1693ef0ecc1d1496988ea2ffa48dc7810e5e3cea3b8c8a505522222388c86d089621a2361c91b089623e22a0c54108ea23b422289108a831504225843f17dd1506626844517c1045608a82de87bf0c8c011411580ee10e438840778c3201dc2f281150a82187c1ef86c30aea1dc40b08157055a0ae434488448ee30b5c0b081570bca186455f84511556226c175863320ea1224314c6290f061dc479b46c382c201dc2a085e5152e114436183df022a25a416b82ad187a22cc7d588b692d31b0c0b0815715560b5c307876d201222541758255113606c4540904e87bf150430c816100ee179430f89f707be15d40ab8abb02c2055c22b896894b33b5c6ac835b1da525a634483f5916a0aac42f43df82c22a5c22b82d712c2115c22885e50d86055c175825507a641d4244896907ea18a43c2864307be453455249f78c3201dc2f285410c3e045452c857513ee2afe0b081570c322aee25e863305d527de2a0816100ee045452c845713ed296652c8a9782c22a260ab8c7494b31794361816108a2115c5778b1514b22c4c57e82d715122c5a549c0ff08692a162f585f117152a0657d849515d929ee6128d068a83150430681151a1515062a082de94cb34242014a3f927a11dc48749f795fa11dc56a4541822a15048118bf293d31744822471182c20f4c24f84b68a83058403b811508ae2fca1c7c2f906a10ade2618540822b47ac03bc5b902c20adc03b87110b920a0408a89e90d8611d48e682ad071d27a6140815705ae166c51f8a510572494208ac2b70e220a0403b82d702291c4615b80770e2227dc532918908ea27a2532c2d702c228fc23a815714ca17ac8648c5b14db0ab44464a6599762bfa51fc157147e17ac8648a650d122822532c59b02ae0ab49014a3fa3622b9a4fbc71100ee27dc08ac11508ea29b41568afb1f562bfa08ad189147e0454554925316ad04562f882ad15c62b9c08a8d04947f2b649298c6693ef0b5c15b47118986058415b80770bce1c4436189f705ae28fc23a8a9914ee0c6c8d24a3f88ea055c3448a3f141629945b94a3f82ae1a242f890c910a527de0b081570d1228fc52f82b313ed28fe0b081570d120b5c51f8b57141229962f590c8947f055c34485f12192213a388c2b700ee299438882d708ea28fc54a471194ca1c4416b847514db2dbc7d58b728e23299416b84750be224ec3078ca1127e06c43b7857b0e2129964368a6524aa2d4c16b8b570bd63cdc08ac1b1022a3282532d255169111ae23a838f89022d0215bc38f056e0a045328076871f01dc15b828123010ade15b807708d60e3c532c47523ed27a68e98a5288d701dc15b9181071f0e3c23584750bce166c24082b123a911ae2f386c30c1a327423b8a65167d0e3e92385e708ea1b0c2408bb2856f0e3c03b846b13d20adc23a916a93d30adc8b6446b80ee0e3c235847522f511ae8bf8aba871f0e3c03b446598c611dc610438fa0260e3c23a846513d211aa523d24b052d27a623a893908ea27a451fcfab153127a623a825b036224fa232cbcd178e3eac5e4438fa0260e3c23a8938871f05848098465071d11ae1588b6e88cb11d415892430bd217b49268b6b093a2c021c7c47524aa2c8a0d8c57b1cae3cda08ac21d20cd01de03b81150362172436184da836301dc08a8281071e0b5c232913102c20b5c0d8446599062b945aa8c8718ca322c26185f70af627a423584651e7127a62bd91ff0e8a1e0c2a0846718550e3e140838f235211d44f4438f95fa11d45724289a39a477208ac1611de60a241c781150502291c51f828114d928fe23a8a3e94db11d457c4a47a36a2b8208ac289022a0e3e1688c22822b0a0413c811508ea0e3c370c8a90552236a1c7c4c315d22ab456383dd0bfa41f47a6411585020452182c3e30c7d045608a8a6d14a20aa452f42e78af2426a08acff9111248ac5da8b1f07c61c4a03bc11500ee1b8426d4077822a1b841c7807705ce0c1423a893c860b05846458c65148e0efc1eb8c870af60c12523c1610dc7126c83a41b188ea333c6658b710af606c41df8c011e9a08b63979154836341d42448c2b18021e043978f4c80ef247c89882e7123e058430c822d0ad61aa40d8847500ee2f2c54b8ccf15fa062c60083171cc61cb439b90090d6646747938cc30a4e291a116c91f24620b9c48f822d0dc611d448f8ccf15fa332c0c5825b0af6300418b9116845b48c43718475199e2dc41168cca8dc711d45e5422d8bee08b2370cef302c10c16370859e85cf058424e906f0c0e15dc16b8ef305ce44c40b0849d0c0e41bc2bb82d71de60b9c182847523c10c160b08ef305ae41bc2bb83830bce11d461a8bcb152e300412d910d1e990b9e5428bbd08560f4c64384bb04b605242d086e305cd045608a83048e2717f45dc46af968e2b5a1efc18b20e5045608a83df0c5724f4312c475123d0e3e8988c82845b15ec12d8627071e08b21fac5f50bee2d8a0d8c56b07ae)) (q (ReplayFast.packedGroup 6 0x34a2006c35b2222443c1a2800d1be2124c1d98df6a18f01cc8635201875a37da8fec1d703be47f46f251ffa3f647f680e8d28a3f702cc12981df06b61d723b2c24b00a61d9433190d102c605a4391821b1bd2160c6a582110a7a0b3c73540038006377a8faccf519e6187a384c0ff1bbd0036006824d0b3a02cc02a86650e121c348fa51f99bd6343612680b303aa0d6c3ae8de70b3a07b46f2802b00ba193c3868d0d23eb11f41e8476b83aa07c40fb8de71bca1dac1a991f3808237b280fd01f03b23792891c4f905de0d1a758d123086d14262848eb0a27f163c21583ad0b693f9689f8dbf06b63f9289fc35306ae3752588c44d1621440602480ec985b11e46164429883e106c2ef4425884a10a482a4ecf85622e1a762c0ab015a3b3a752cec512410f861f08ea5071237ca1f0c38d070a37c21e6c0ad07c20f32776c49f08553a5e0508e96879b0e141e6414b913e22ac0a588229d8b44fc44d4e69819a046a6cfc3e71395363e7628e689aff386477681271ce1088e1118d7f1a5e087469a4d7f843e08846c04d339b1e14fc6cf42239a6635fc1118da0a163008400f828a996715b48ae4cad865242c435b49a393463cea5e0c9e308fe32ca4d0c9a113cb11fc23c8bc0885f10bc4f284791959083e814877b0092083a0aad10102a943ee0f7851c895312a40a0815280ff43ec03f51e981aa208a8f3c4751119155e1bd8556a3bb0ab44534bff97fe18c28ebc51d0a6d27f655482b313f9475615c888e94130ae450451d3951e250a8e5c44b110912e60ab84b8a38b41f426f46e98dde1ba28d8c1d303f54696250842aa33703fc00e81d295cb222c41780d512212a2e5458ae5129541a60599068841f083410781b4a3133e6428e4c3f830e3b02547cc3f129217845474c3fa352179c547d02b234a250461f85650ae646244628a8f106611e44995189987e15cc4398565128a08048c491b1061646944a08f3b0e5a1b54163827f1155462661f857310e615944a28439238a223c8cd8949231205fc81482971156231413c85f10402183c3b786d7058d466e61f857310e615944a2919b128e46944a0852910aa061c12c8ec10e6e1acc4558c5b118a0b5c15788dca38b10e461f857310e646944a0818b231225242948855055622aa8dac179042546c68d289412362252461f857310e615944a288f3162246240bf818b111e0a5c45585dd0be210048bd8914a31346944a08c3f0aca251465085f111552c46588844b231146c63029044a35f36241ae8f62a2d300648b4519ba336149c42a519b8a4a466a8d4d105111d4696291852110aa466e8fa8948a3270d847e2518b865210028c4c40112292c462258b6307ce245255cc04f2311295e52b8ab904022c428c4c05100aa356a09ec143027a3542687d0f903ca343a8c0c3ad236d45fe022808aa2f73d3422589a2a2db3b34228916b809610028abc57d0be640e28aac3d7073d4536413883d0562208a8a4c21104261dec34e81b695630c5426f4a4d949a2ac40c28a66949b06240c38a4ca1f300ac87c513b8056016a898c01d01d544ae7688d5706ba3b2a892c4bd075a12e288bc21f0492097a7d2c4f31f4944360bc82109a1f343c12f5101a1ae016287cc1e500b12cc62f885ef1661432600b90c8a1c3007c00b85650ac60cd2834c24d20d21d9a864c01f0669426e010801f0516442a839d1a70ca941ae2b3915ca0cf479c447504f82e6072a809c03d01e13ff600680130ec9335e2b18cd69ff341e40fd4fc98ada09027d2c04d036d3d3e30b856522b908b62bd822d1d813ce61e183150eaf167c3ab84de8d371a6c15f4f278f02345a77bc31708963b5e4d184e69d1f1cfc3c24e57a012426271cd099219e3472712c0b320d50b2e2bd85eb1a2e1e1432182ca9ba715ac2b982769a1b02cc8924d098262045a32fc04f0cbd341e599847316691af638686bc9a0b1dec1084cef85e60d02671c215042205ec2ab4cd789961562667c56d20551dae0b2876a999712243144cc98a6a158c8ae4cc389821e043c187850e5e1cc4321914893af15c485884f48cd7159c33547778c3a1dda3b3c24d0ecd000e151800282a302140a849c993ae272235bc56f0d6d1da61cb90528c77014431d420384061da23b5c4f90ed63ed265dc04b206a03b2652c19f052d32762bb859e992b0a1414c4b6d833e40a24c8c99108f22db2649c3bd2326128a648c3b107560e7a5d9c1570d112ec65d88bb309022eda645c22121c1146628c85de990f055c09d4afda3fa11ec2408bda8893112457e4b13865e2c4a641c3eb023931fe09d81370182374a63ac04b01e131961f68308957733bc55d4b49835e2d22631d21d1091316e1008224976311d45d84c55864e0fa42034c4f8c1244ea626c11d026d30d66148fa51c8608847ac4c29985208741118e389853389410f8f4e9847308c30f4c2582da085a611d0f9026d308617d802297ff0ee421b4bf38bc615a45e6d0650c3d2f2e29f82049793039c5e3c407177b177414c4449a3f211342244bb58bae1aa25c5d0650d512df66d88fc306ae3f2259ec5690bc6175c30f4449965e2cd42248b3c9693405c58b8b4896e30be458b4b63a35e462a5aac0cb0bbd2d2606e8298968f03740114b1785060a140114b13864e2c4a314c5eb0c512c566d684131aad2c4e0738f2d0536) (ReplayFast.packedGroup 6 0xeb41d48df704c237c2065c01d03960a1c6f580cb00a6377c0a1807100a202640f881ed1a521c046f2864521f1032e00e8d8704a237aa04fc0cb013e488a088c0530546377a04fc0531bbe0a8c04f40cb813e014c6ef801d03a6031e1518de6813f0edc6fb80531bbe051c1d58df3242e02d404c83b11be201d431d405f883a040a029c0cb1bce0ddc0658de700be044c6f48053018e37840388099013e37bc1db83b1077237dc6f88df9028a11bc29f86630cca0d0c83b8705148644641ba87730a5e2be41568cc6813f10946f980cb1bce017c0898de900a6031c6f08071013202d41618df907760ed46fb8df1028a11bc179809f0cca428c3828110858705a40638de10132005c7da84f90d3e431c37c8145058637dc1799228884b017c0898de90196379c0638de101320eac1d783ad1bde37e46fb84f9028a431a02fc0cb1bce031c6f09217085237cc6fc83ab075a0ea46f78df71be213e4237800b1a5202ac0548deb1bc60ba48698df506ba017c5fd4377a3fa37ac0f0901f1a51044e0658de7018e378404c8113028a37dc1dd83b7075a002c6fc8def1be634a413ac4f90ed63eea089c0cb1bce014c0638de100e2026400b8cf519e6027c33190910cca428c83b87230de61c142128df902260ec41d983a91bde37dc6f984f90586004c1778fb51bda07548fe8deb06ee14f42c1859b213a09d40a08d2886ef007c00e8213201e0e02161d1112425044e0638de100e202640658de700a6027c85186650e0a10946fc90910de602d400b801d1be20d0c10c82c3022637dc1db83ad1bde37cc27c910f24250d0e6f88df900e2026402986650e0a424437986630e4614f434e837508de37dc1db83ad1bde37cc27c82f30b060d0c1e1837286eb007c00b837706ea0bc41c183351bd9109605a801d07720eec1da8def1bee37c4237811305e61092214d217075e37ca1e8c1ef23f1032e06580c9003a33d467981d307a237bc28b851b0bbd0f466798cf50196032400e81d3013637e40e580c71bc202640f88d2908520f440a28df7075a37cc12891f8885302ac01f442586ee0b0c90743d183e234a402a81d500e2429401581ed1bc902661e88df9003a026428681d287a309346f58099050f0074128c1ef039502761698de08137145428c40999bce0f4417082531bf20ed46f883b91bde0bcc1dd8df704a237cc1278de9049637ac04d8099016a007c00b82c3050e0b4c6f0846f022619ec33f870506ee027429e8ded224237940b286390056427469443d184a637e41da8df1077237bc17983bb1bee093c6f4824b1bd6026c04c80b5003a16541098219045e0b0c1698de51bc20594089867b0c7200ac254425184a605de1d78df882eb102c2538df50842002c6f78d2906b633ba031c64119ea33cc2128df702ea05dc2148df502e600646fc8de904a201cc90b83b11be2157c29f83d100c634a21e8c4a7009e0d94604906f182230545fe83d1092e18f2320c02106a1016e054805a80bf002c6948de703c2379c27b800b1a520d7402f8fb9211237940858de880bf1a7c84b86f90c8a0d0c003805e8a230d6c90b805504a201cc0a0820703aa1d740f78de6840f33d467990d88383377c205810282830b8c90b82e91bc6050484381c0821b07bc138821b0aee1f4c19d8cf519e60ecc02e8df1221e1bc486587030d4a14445e58de904a214fc3a78641040e0b0c0868de121ba46225e5c3b31be2443c37c864f06b6485c117913b1bc91a9674481cd02c737a40b1820584a22f2a02ed21709ee002c694835b2456379c0f78a2b1d1207341388de51bd20eec1d98163043600ac6fc8df104a214fc10286a50c92079c02e522b89f2480a914c3b31be1488e2898de6a4430ee46fc5217815a12a27ddc1e11f75042e117810a9cb705e410c4d87815612a60058d28892708bc138448f83ce3792088c111090a0dc20e0c0ad095103f60f881ef03da34a46f283b903ae37ba01fc1ef1bd5002e005803f1bdd02be00d8064807f00fc6fc80af1bce01ac0fc8deb075e47cc6f940af815e018e0f88062815f07c400c81cd0a2614346f7803f1bf1002e0058de703e2361a005c3b107560edc1dc8df90926094c80e8de502ca06ec0298df100ea37dc6f981dd016616740208ded1cb6002c0e086970d3e1a64381870d2122027424783ce8017379c15180af1bbd0026004800b01f9484e0328d2896ab04040648b5480af102c2098056a41f14f410c4d878a26361a6d2d10b1b49480e1dd8df8a3e7092c05983bb076a37dc6f8807500aa1dac8f986f32122466e0a381451bbe057c6f041d78ed601546f580b303ca00ac02e86450dde075c6f3824b23f637e41dd83b51bee37c40a68cef028e05142058ddf1ada37820ebc76b1bd602cc0f2802b00ba193c386864d0d76191437781d709ee448c6fc83bb076a37dc6f88cef0826466c6ef51239bd60794059824d23f216747448263043a37a20ebc0b3221e37c41da8df90b3a003600683d080af04046ef403f9f8237ac03280411bda015c01f8de52406075c89184f90dee41dc7dc44939f8237aa02bc40b00ae104c6fb8fc1075a37ac2498df2a3e70bcc677834323e637e427c92039bce07c403551f388160eec6fb841300af377c02b81009a1b02b402e4493808237b4177849300d51dae1ad835323e634a2249c76b1a1a))) (q (q (ReplayFast.packedGroup 6 0x1562058005001a379c1258d87001634a402780031bde0ec46f880750cca1b7c39281df000e37cc1dc8df90b3a434410d83b71bee01546f48cf519e612642c28df50a7a106c20f91b480ab001c6f980031bde00140068de7001634a40ef8d87009e01cc1d883b91be237e429f906905c61a8a003c0cb000700243848003001a031a001c00d1bce01546f98061001634a400281df0496071484b86450d3e1be40018d87001201640038347081604046ef81472401000e00480030b120172030c4f902ed017602a8df3000a00346f3824b1b0e09440bb4003800a00346f3800b0005015619d8005001a015202bc6bb0ecd00360068df3075237c402e80571bdd0176006811080af00346f99201001a37cc0028009075e37e404f824d05e601d46c3800b1a52013c00490910de6017402b834680bb09346c3800b1a52013c0a6864509ee3a0c87c8de4801b001412a800b1a5201746f7806109ee14346fc91f9049a167400681e91b0e002c69480cf004a001c016802b222237b46f286f709e605ac35d81b50436098a006c59d001634a41ad8d870c8a193c377870d0019018602e8def000a09540058d291d06379401581e5019e193435d912300c2026c0e6406180ba37bc00282551d0637940058d2903ca00ac067864d0d76448c07e8df880bb144c1dc806303a500166f5800500ba379c289806080bb002c69481e11bd6017406d8de5021a37a48448697219605a41278073021602746f98deb000a002c694804f076e0ec41dc8df71be237e4102814122050436085809d1be637ac002800b1a52124c3eb83b10b3637b46f8802d06c20f3206dc09d1be637ac002805d01b5042e04e8df31bd6001402e81d503ea07bc6f28de701b7036c32290971f72488206dc00b1a52485c68d409d9bd60eac002c05d1bde02740058d2919ea001406d82710b5e1aa40f381e11bca379c0d9851f1455036e0058d2923ea08e4247400580ba37bc04e800b1a5233d4679810b1be600140ff83b51be2443c37c864f019e00ac06d8de4800b37bc0058d2900ba042c6f9921706b618d4002809d19ea33cc6fc8fb51bce04346f883b31bee14446f48fa90c3d04366f7805d001634a40858df306b6485c00286351bf23ed46f38cf519e60db41de86570219042e02e809d001634a467a83af0b660eb41d48df904e237dc6f8810b005a00ac6f68de509e608e4089d15d0a75042e10d85b302c6379c0898de5021637a429f874c82273ee4345811282c70bcc0b983470de2432c0e5904f02c505ce20981c08227086c67a8fb902ca1a5c0c890cb09ba14ec102915d046237a204ec00b1a5207540fa81ef1bca379c015809d1bf23ee434f90970df219140678df3075a0ea46fb8df10fb2070473e40cf86b6343204ec00b1a5200ac00483af077637cc6fb8057058901760058d29001202746f380cf03aa07d46f2802b022637bc27c8df9075e16a46f9835b00ba34346fb86450dde0ed46f8805719dd044e088800b1a52033c0fa8de50056075404e8de709ee485c1db83b1077237dc6f88df904a6044c6f682f906a205cc1b28df5084209846ef417380ea485c0058d29001233d46798d0d0cbe19140a381450dde377c6f0842d084e05d4210811d05a2100c1e585df070613a41984113877e0d841f083cd05e234342bc86450dce0dca088c3ab1be5033e103809d1bce033c2d485b31bf237cc12984f91bde002c694804f07620edc6f88df700ea0502067c271013a379c0678df3043613dc0058d29009e14d426e81111bde0d6c02e8df7022637941178de900e6093c0a0411383b605940158d0d03221a443264111813a379c0678df307620edc9108df71be201d40058d29009e094c0a040cf875e37e427c80cb875637ba04ec4f700c102661a9880880ab37bc6f380551bca02746fc91fb095101561258055242e00248ff8df9076a0eec6f88df700ea0bcc3b58098813f051c384409d84aa47cc0eb8d28813737e41da8df1077637dc3b582f300ea015490b800902e637a41248099a33642443798057068101860f781d080a7132c27a4003800634a201fc2e904dd00260048df70136027c6f7803f1bce00246fb809900160eec6948df9075a09d46f9403f801237dc9018053007e00246fb809b013e37bc00e809d1a520d6c06584f7068a1be432781cb013e37bc1ad81d500c1032e04e8d29013e37bc00e83d10399014e0298d29013b00740f881ca80a7027c6f780531bbe10446fa840b007e00246fb809b01320074088809d027e378c25984a3001237dc0658de1019e033400e8cf519e618b42ef850703a504460048df700ea48a204ec0510cca196c37c800703a613dc888403f801200fc6fb409ba42e00fe1d68df2801300740048de70396026c6c3803e8137032c6f08489003a00246f381d319e633d406780cd013602746f48073050d02767aa83a48013044404f8def013a37e427c80531bbe051c2098099016a044c00490d4813b0274214828780a6377c0a3809f1bde104c04c80b51b89027600e807300ea37a46f8809d0aaa0862128c4f923fa094204ec0cb013909860a387dc84a30e647fe83468197032c6fc842904a1032e04f8def0196379c27c80531bbe0944151811284a3014c6ef80cb1bce0a8c0298ddf0286026403880b50c75044e04f8def00a6377c05a92171be6) (ReplayFast.packedGroup 6 0x1cac5fd8ec10a52061c510406d8bfa130c100806c9803290c0a68bf78c2a2b0e2f0900e828311d40a0431f863e3b02521c14d14862f845f58bf7237e2b0a5fbc615171e2fac5f28f8514e22cbc30a8bf7143a2fa25fbc27f0986080410382c708e615dc36c8be320de316c1f18bde94870534521847508f6120c5fb89ab175f0f4c5d6c49f20e9290e5a58beb14862eb25a5c47518022d2c5d74c6b8ae602141224bf988ea2fe218fc31f0e6d316e13f85f10e7930ae00e9226982b173c1d98650972311d45c84c118b2a46da604c4d10b22157a601c6f920dd05360a68bd908ea2f5a5fac48508f22f620a6c47702992fbe2b18f60979722140c588f496970ac45994ab5855a2ad25a3c5911ea92be6191840095d305b48a44ad585d2436255dc0e3168d2ac6850860e94eb234c47e8a43856222821a1c3431a6d28be278915c94570d5c7c342e7898a0b9a015c02b06d90c76014836c85df0bbc18e4a1d8aca1aa24f4c1e11b611dae073876b0d011ace07386b30d01274e77a8f751c4e3dec7bc80371efd27160b98160934f15ac35449158bea2a5a404c3571e691f7610091428fb30cf42bc8dcc8faf039c20347d38b021d1a3bec579240d1dae2ee84068ecb039c2044169810a05a23aec57122b91d5e1ee85f909820c5c8e2474f89820cf426f8d190fe91d366d590851b651c9e0ee8d808e4b107429a47238ada1aa238dc5790b3d07960f28d9a8e13012c90547058c0a031c2c886611ea919fe1f1867e8d6717742014127a21a1572091c6b31b1d04860908127024639da090c00302423882374d13321511ace6bf81290242381a18fc6b318b5026604c847b24690266655847518d500ce1c6803306a60bbc04c86e9063d1c0603780751c2518e62f786388dfb01cc03780751c6902e68038406805f029401780b881a3176406842c39e1e0b0c700838d1dc109ce17482728df30ebc25b413f888a24b209ec13d1ace04fc6a746f789620f62378c1471c491bbe0cf829c8dbf2d0c670443f887e2472360c2d11cd1122e246848b17e9188e828862323d91ad62428481134d1a9615688888d47274c24189c48d4320ec06a8896843f00bc052821f017302e409386a08d3f01cc12490908d3b2d8c47e469780e601bc71946918bba0fa41f5924b0d011a2e1d1908f073d19fe33d84c120f919ee2608ab08ccb462c2ec86b68c83181c320466386c60d546a4465f8d763e5a0cac1950342008a050c0a11d69196e48f883d01aa2262068c0d118e5036605b80d88c9f07bc877823e8b9317442e485d70bba396a320c4a11c5518f606481008c77174431846398be217ac5b24635a4920d9a105c4d10415129e1e584a686eb0aac1ba45bd8bca367a2d9c0a5222d045626e811480ef137403b45118b8a14422d4c56b22a9168e30b906a8b3b09ac7e445558c1a15520ebc13303ad162609681da8b0b181c8d2458387ce45b205dc051017515562f58aba8a831504315451f95662b52180c2f90602101a28dcbef180612445fb4519a3ee478228bc0492095032e0658fe506ba0d641aa8dbc8197032c28b836306be371a28bcfdb06ca36e2065c0cb1fb9145622b84b68a2317342ed85d30399141e07280df18e514061df85a489d349247ff44a98ada414a253c42d02c112662be9036892f1bf439344938afa330c8a8448f88ae100a237c57320a510d6313877d0b4510c60868334885b15cc7b0441d8c02411220ac5e505ed104e2fa83dd082a1c6c8b340cb81963fba07dc4e11dde1072008c0a1004e0164322866f0dde01bc027814701f2104c852801101f606fc1a3420b8b22082c2af8567202910a626091511d1e1fd204ec57d0139109e57492151229109621884b6884310d405f8a92883b09f414943e194ea11cc53943d189de14d21e6c9e9052d0f2e2b28f6080a7158c029439984fe1d821bbc18b0e5e1b042de84e086eb0abc441436d827e43f21a2c60516950d0e6de83871b750b0e7878ed484eb09d41618a2e8683012c8c283368677228415788d2860f009c01880331b050b1600c801d01d90b0e50e82750626288a143c0e301ba31ca13ad11d1439098e41b891901aa224a130c91b1855094602480450271093602781df04964292118c20123d908be0629172840f150c74f82c6840b1a0c0d6805c83b7030408b41d7808602220e6c03506a107162e185cb201d070601082108323007400b81b482ef0f142cf4175860e0e020b9c6171a2905ae195840682d315cc12341638be222a20a6c48117c1050624189aa82231204617410d803e006c075410b8916329a07eccaf247e333206dc5e31e3d033e19e850081973f941b08dc8818f13442658532813f01bc124821f21a10276260875681370c2c4d1406387ce462a030c28501ba33e202ec57109e901562308402801b099c175400b835603a414d40098aca15cc0b04007a39e477a002c0c11a11000e00480031bde00141db809f1bed00160038df3000637bc002800d1bce092c0058d2903be361c02a8ded005a0d8402e865e80ab000c6f782f900a9017603a83b11be101560038df3000637bc0058d29000a00346f381df1b0e0ee41d88df91be2167403a805506a213dc3b24055801634a402780051b0e00346f3824b000637bc1d88df103be053435a80071be60ee46fc859d04ca0b8c02a862105bd)) (q (ReplayFast.packedGroup 6 0x2f8c2c5414d8ef6039c0a649a98c321aa24d2c6910805020604089b2930b26142418b2e884b0f9c21245ab88a216aa212cecd08a210924afc3d7097923c602a82e08e8f48dc47946b58a36123424a8bf086df039c1b745c384021d1a263c05511fd0dbe5fe84028657055c69084b8841b185c50e408189062faa036c617098d015602a832b00da18548e890230102115c34e4081841a0b5c040417982f2085a040c61500da0154195853123a202042f281730c26170c30a84a910d222141b782ab14de2cca1b7c18b142a28145108a1f144a286c13e85fd06dd170e5658a228103039c0408bc8841b1d1447889a505b20cac2ff805500da179430a82810b86271435a820d20663a1c91d895e841b158410649a580aa0b6403685e5239123c602a853106551d1667988d28b8701b4657832a86df08042618eb906de1d148a08fb08b8312145ee432b91fa29d416b85c10656047c02a806d0c2a105434e432b80aa1704036832b11e2185459a841515910cae19585c1917623d42e185c091e30ab444245c180da179402a84330c2a0bdc0b988f10bca333c5988a4f14de170423c89a88b8309fc1f189a5021223e426182010b8126964d289b106de130c1008fb094df11dc5964a4f88ee29ba2e1c06d0bca015453a8ccf086623d42e18bdb02e629c45398ac5149e2b045638895154e0f8c75c84c318b61d125edc6150e46179417b815701ce2fec67a49c5895227125e5c04d200d27162f289c4977b1ad48194bad8c2a12a2564c47d16590cae02a806d065620a22e0cfa30b810cae2f2861501ce2f84391861f02c215ac195846107ce101c8648708935b1cb43a092388df31be4318471388ee269202ac05508f223c202ac05510511a7634e848508fe2f6a34ec9ad08fa26921c2c575205505060238d2680ab2b2416b8055204601b40a083850c2a2b2402a80e70d3a2b0c4348f4f05d6095445d88f511f22f2c18f469d8282015430a806d070a17941ff861f0eee1a741d68705a3de0e8234ed1b7076a0ebc1d041418c2a01b402a83850282114c5618f4f0d3a0f6c47a888511de228447c871310d11a760368055070a18542f2861f080e0e7409c85ff02823d3c8c18dd10bbe40fc29483fd87fa212a0a0cbbd02810ff644283e1855622821c2c06d07c20e1406f8c4d00da0f841c280e5159218542f291e50c3d0e16564815718050d0e1a18f2f070a0e3469d43e180da015419584571805020686485e5230617fc30a861f008e430419a910b053a42c202acac900da020402a8bad07c20ff42e78cc307660eb41d043e180da2b240408055175a0f84328c13701be04721f0d01b00da2b2404080550e0a185403685e51592020402a80e501ce2e3c2118bad01be194430f856508c21a7410a8273186a0f825d6c06d1592020402a80df0ca203945d685cf1a192eb630a85e50c3e0e748ed87058942181c8408bfe8ca318542f2861f02ae31341cd8bac80ab18542f2861f0aca1944382840700aa0e743038139023a37442ef903f182b181c2508b008e0b18542f2861f0ca20fac8c1839d19dd19460ab8c87026a0e7431dd0dd080d020630a806d0bca187c32880810aea344c06f80e50e0a0f9c03391970942165431d470580da020430a85e50c3e15d46668c150a66082c3824ccd8ca201b404086150bca187c2ba8d1308c2039c80d8ccc9a270cac23086150bca187c1f3840721c21c2608e920c8657100c20483eb07d204743844081a03601b404080e5065634362ec900719860edc317853322c2072429d4cc38c62165c299432b80da0204195865119864204684c4a117fd330e30a846119990206328806d19861944036808119df101c68484088103020409c90c902390206195861500da17940408cc6865701b432880e70656330e2e7860700a90cae03680e70c2a330c09c811d1ba20cac7964cc380da039c30a85e50c3e08f414e4651959201b466186510b9e33bc67acc87217a101a328c6150bca187c328857499df037c072815701163132328c49f0ca1330e0368ac90c2a179430f918704764312564c8d300da179416c8cc3094e33d46778ac899eb0b648f5806c9987330c67a4d0987ce118267ac2d900da47ac88f4cf3910a33be15488a0999b1794201840101ca331e84d8334998701b4657c4572045329e37c91b6980723cc23e88ea8e131c2419a4ac9959211f45604c01809a035a5fec0e717792fee64181348657039c2f2900f0356066c91280b88283039c2038c8d06562c5c14c406d80da0b5c0a04b4b969620a25ebc2c505351ad608b81db0322257a0a0c14111d919ae2b68fd08b171ad45eb420d8bfe0834137913e841b162c335820d0b9a344c1d9863097f31d0c39d4b4b81aa22120a0cb4b02812f9624e845518052d2e5a5806d17f217845f28be9885a0f2c08a4be588ea12045ec4acb966e0aac5654be3890612044d24be18bce05ca5efc201040d2e461d79074971f15cc8154b1b83d2364a521c56b205501b6521814d00da18548e845c38c2a15ac30f85c31dd92ad64428a73855a2282538cab5163525a630a87228e5718544d3406d829a290c3958b8f17ca2f845978bf714e201b491b8be280db09fc7798f4f17be2fa41f1806c8e5725a40a68a4318022e445fc847514e62ccc13f872b1e9e2ff2395c4c304020b1c10386d90af2) (ReplayFast.packedGroup 6 0xc6631c860f0632285445843198c7231b450a860e861b18340a68181059a117c243832b13610b361408297053240cc073811781c2045a0c0c2810c1a10e42a084451262249c49584c30af63ce448189dd052e0a642008a81032e03841ef40158c1a0534233801508be060441c84671f5622c42338fab0c72183c3b7870f0e5e1c448a983171dee137c0bf85bb1e460fda0c0c4670e0e0cac4f886c312a9005631c84670c1e1dbc36b8015030214047d5830d059a2642186c99708f22e82166d0e30c5211a449c41819f5602f663688b0802b18e423389630c1e1dbc3a186d712aa268c65084c306160c5418c830d02fe2f2414b82790ec202f400a897708f22a6200ac181002902f64cd84791749005632c820109da0b342368371017a205400a4467888a24c446088a710de249c495827f040215ec2618206885f0a84306814d04c22d8c230842f08ce3eac63d446788ce1b0c255c4ab19c91b0e31c860f0ede1cbc7a6892088cf31e423d8cd8885f277420180e7085d0986130814d054210844e58466890f121c5ab8b87090601dc4ca448797ba01dc618446788ce1b0c24388398a023eac4d08483107126864e7847918c1121e2438b5708ea2dca243c5f10c1e1dbc39786d70e8626842438f4d17362a1c13f820109da0b342368c66934331e423a8cbc8d871c1c79b876f0e5e1b0c45688b11e9a2292361c7071e6e1dbc38886c317751c4679b876d201217ac1588a1c8e0f2f4c45b85f10c1e1dbc36182b117a91b0e36b872f1e9a2e5a233c44b0e222e7436188a5117e248410085f116151086304845107ce3b342c1840101c210841a68b71148d0986304860d04c2118c64b89c904c3272c1f3826101ce2f246908299191a3744906426185420534130842f885e3eac5e0847308f227aa130c3e70c12179c21c844d16221c1c54088ab10e625144a0894b06160384210857b1a0209848a1834d08ce080462188c285430d1460a86150c1a118415086a90aea2a9c5b342a1982a2684081860d068a118402a8a8f0be2183c3b786d705ae08541a286150d5215d45538b951d8e0a841638ab5956a22fa553caa713ba2be464049a1960a0d140b089a09aff17746468c809a5311d44524bbb856224e423a8bba9a3722a423c8822931b263423c8b68960b30541a280550c1a2a3c2308d1b16092e365a6847b16e92c165b38a7d0be2183c3b7872f0dae2c1463d8f4d20062e3268dc9a1134b039c4d24cab94e2492c14e4c979a42007c1a68d1a99030a0c538816b162d268663789a0951f11345474c6d8562238a5e1c2b117612e5e8e188bf2006454a5c6c2b117192e5653e8b951786080455a4b9598da08045ca8473172d2d9e8f1847b16cd31a68068c6898db325c63649f1990a120c4f84c319242120c41f497194be120c4b84aa78c0a18544ee85e7052e0a642ef81a5154d27762ee83eb07d2291a4e0cc3113ba11dc4e04c3188f212146184c6f8562208c23f88aa989b17bc2f888a6960318145804c2d928211fc41a4a6f94de245a5ccc19d17ad2c0e581847b15bd2a0e6408a8320062e62599c0e70ed6101c0d78c4c93df2ccc4ccc2370115264e23c893a92eb264c4f78975200626624dec9bd090a30b221fc43f125931761d689e7875e3c424e8c9e713a211fc63749e788f6120c4f343899ef236447ba83891d2d306e2628ea8979f45f460d847718b92c161588b05179d2ef62f68caa933b26741588ccc8d8340a41408bbc81e71b0407982989a43344c0d281971a19346e1f68a929a2b17741428a929a270a5c14e80e3162d343658b8abb0531267e46e847b11ad26764cf8483133933ce67982b119eb2294241882299e718348a6848311ad33be4c18483163d338e7b388a2999f0a5c14c819122012f5e1418bd6999b333459f8485131133362418481130d330e13f8bde995717bc2f88b5e99370ac44704c7788ee11f46554243848609024c7cb4f0906263a62dc2ad115d31360ce90069867039c62a86b308060fac80b49df91660ac447249c39866270c23b89de9867121423c8c32980711344a34bfd864e0a0c5384bfb91660ab444b4bf590920ac44224bf1890a11e45a04a07908a0ab4421496b92d612145034beb962e27665388298937b276423b89bc97c7120c4c94bd39d9e2f4a5eec2b111bd29fe53f8b4c97b731dc23d8cd497a32d34241898c973b112c48b4a7f88ea2da253eca7d14fd2cd606180ec96670114024813a893b127425d4b318bc615bc815419987d606620d4c267218906660d4819900452cbe23a84811865133e26684cf14e12cb623c8485185d090e8d5824280f320d4484807910e926be24189ae959b008400d81b49597005c0454ac987ce10da2adcce30ab52b1680385de958300f42034a7181d229c255ac47508f62e72553c0e118e52a068b5840294e303840114a6f890611d44ec4a4f88be0caa50ecbd11a2e2f4a4e5c77b05020a5c0cb81a516da179c30c822f1396326c14384d101c226c24e5c22f139505360a68ab488932b3415684488a0317ac19590c50872095430783cb8c521dd424486430a0241d20a6c8fb11e240a40bf88f5098e17ac0a68a9711f105364788619029a20a450e8bf4829b23c42f383cb029928961f68c9a942b2a043b649b185020a5c0d290330ef626ae06080ec8e272fd438989aa8b17))))) (q (q (q (q (ReplayFast.packedGroup 6 0xade39787431e76486415b47d787ae27dc8dc46c392de11e452046bfa3a6252a236cb5709062652235c46b2365112e634900d0d7d0dbe528847b14a90cbe4bd847712fd087610e86c2801706b40058cf918aa0cbc58b42cd83b60b5205ec325162d026e388829880ef02f403b809b059a229422588a0859b026c03b84391a360dbc53d409b8562026c236807681370ac43eb82cd104e29ec04d81a7040a121446a47d7859a01dc21c8c3314f50b3615882cc8fa71f4c242847912091f4e41884771055133e2678820859b237c3e982cd0b5610cc18588e91e761cb415982ad201221244418015233a23823e9c7d300ed0b3603b82cd11a51c06193832f0e011f4e46e844d11a51df6481844511d51c6e4178445105110fe6bf82988483160c120407780ee10fc559889e887f01dc21f4701962e0a5a341c4c90b79188e2318a928b072f2419385008a3f2e6414090290ef639ac0d789aa887f183428f809a87bf039406f8682848318dc0738c011791026e159884880ef026c458809b048201dc1ef85830fa6188c53d8015034e1c0438d8775087e190c3be89708e031c041028cee8efb263c452877d17c51f4e29686228e03260c2428b1c8b07026c53d82410c460f7c03b8cf50b56160c1938b171949188e04d8a7b002a0f7c03b82410e361dbc3978cf30b560c2c79d898c887f1144031863e87bf026c03b8c6f164a11fc4c1407794f6188c03b424794be11d4531407781360f7c21f824114f6091c26c8015114a11d403b81630c1d01de03b87010ede1dd4397864311823b040bf84688e03296c5958b29053e2c6203bc4d900ed10fe53d819f08d10f7e04d824114f6091c1ef84d9114a120423a8b410e560b6a1efc24114f6091c1ef84d9013614b403b43df8bce47244b482da848f026c5b3809b14f6005412384ed06160f7c21f87010e37414445747018ede1dd439786431e76230459343df813629ec00a870102c2039c31b8d2107be069400f8715823a3062380c4ed0616091c5d688ad23e2268a03bc07714fd026e04d8c6c8d4340fc8cb46918d42247204dc09b14f6188e0d38469a0520b62134c3c70e35026e5ee85f104d2183c3b7809b0e5e3d340a6429f8402188a134c26908d2026a134cbdd01360a7c53d801504d217c403b82b11936219c45c88e904021f4a134c72b056209a214fc2b101360a7c234c3f319e50a7e53d809b033e3294814828308d209a624088d48137401453d82b10be209045ee82691072279404d85aa84d3026c2764241848222c463682418d221c0453d8015177a183c3ba873f0c860904134852d11c6261c4ef82e7115d09a653d80150e020a7c3eb88a4848329ec00a8bbd0c1e1db438a87750e7e1dbc3978701053e183422f8269048220544528f4d16ba2e041ee8481209a2d1424491b9171920564bb898484d32ef40a6881522f62292120c19f0ada09a41204987967229743be8b3a92ef23c403b8b3692eb01545f648e396c22d7c3be8a6091832e14533877d17011f5e65288a7115e09e41ee90708e030ac4348d14f053e183c3b7872f229e29ec00a8691163e2c8459483dd098a1d8413c829702fe069c68e8b268d231cbc64d84c511ae23641ee8399117240a40bf81a71a3a2f7231fcbf1130e11dc4c544ed8d221f5a14fc4ed177a183c3b7872f0c1a0a7c53a8a7b0c6e2f24123863f02fe0c2c2738bdc8c7f0a7c2768bbd0c1e1dd439f876f0e5e1a440738247080e0c2c4588f3b102a419420a8b4508ee2da2123c1a70e010906120824720023fe214fc4ed1a36183453a8bbd0c1e1db43ba873f0562326c47188d9098a0cf427f829f0c7e0f8c46d48398c1a4532267c4791119081635b84cf1959002e796820500ba176c0054815970a2e045c182e716b91c462ee8c808e1f18644e244938be6124a380cb1316650e9e1eb83a68b9301c438042cf859e1722122c61b224e0912383d1611925027e052809e849b02ac126415581520552361c0ab1a1d18e683d910c85cf17e417345019692344a276c01514f5135623c8ad0890f012c390446785ea325408040898dde03a45b6826708ce0222236c8d70896234a21fc19f0c6d005600a819f205200540cf85230c1a149c0a682d90dde099c2178467033e1bbc133842f0a4602241988721218a118c21f442f808600f432781fa8113099c377819f0c6e03a421780890c9d045e30485db022e2c5a234c21918d5119e0cf913721de10ba21fcca50bb617743778d2101c610bc28981f106120ea4065442f833e42d2210c5db0ba2177418483b50a390fde18b831512010986302861504c10056291801487bf1a446468d20802b149c00a4371862e2cfa18cc48512050b3622288d8854313544ec4015802a18341508a85059a0f7c21f860f0ede1b5c4ef83191362293c1b84319861a11ec2418319149e25d21efc2a113960b821b8c16113a10c365418b52859b0b341ef801505422a141b8860f0ede1b5c18680e7132625d2186c9dd05320a742eb82850d520c3492543df93ba00541508a85139605342108c030c1e1dbc36b831908fa11fc4ba80e7179218dc690830b02fe323476b8c4486e304fc4784319953e33845bd900317510c36646857484c331cc562418189a6486a08bc34d0a390056130814d054210bc00a828103020c3418c8501052e0a644d881172065) (ReplayFast.packedGroup 6 0x14fa43cc5d719651b064e886c082f30a5c2e885e70bae40a42ee817905c60a341748095044621e22dcc92b127212544b14033806616e228fd259066d00ce2f380330a3e07dc14b829d0bae00f62e885db007a2cd24f3c01f003603b24f0c721053900ce019860d08be18f45cc851f002a069c3b98721009633fc2b791b1136a0ba489241638eea1cfc0b146ef9f120d5c7c8451f806618f43068539099241942f386ef0a3e278414b89e38bba17444f249e18066278431e4901857a45c43648d5522b635a240ac64b01411f6625889e68a7f38c4723853f1c9918f63068533002a14ea28dc8fd12ca24bc48f895b0bf20f7419e84c50af2446a0ffc3af07561472019c03311c2247a062c50f006f00d40114033818a01a406282e3051a00dc14b9029053a175c14189010a6a073c01983b904321bbc3908fc7004a012c02183af076a07fc04a82230686205204ac095091707a40f381e11e8100ce26e82e3052e0a0c06281cf079a175c14e9029051a18f416786ef08b61c847e3801b004a012c02189e3006612cc8db82e0812b02b428d403386a212ec1d9809500661a141a181d91462286c51987d914590256245809493c709c44b8c4b505d500ce6c28d8d1a5e35f46c48d8309f200ca48acd851b120d4c6c14901806e1ad2360c9f71b311ad61e6845b2052140a28dca2108ee286a281c34505c1122e0f381e11e963cfc29f8f4487131ad428d848b181900de06285e713c618042908175035600dc2818a150ef60a962cb82e082eb179c66785dd0bae176c14089ea806f0b8c06289e30c0225c4830904508b60bac25a85210bce05d43bd829901e617742eb85db059e3e1485c89f1006d05d6300904508b60bac25991b70a4243ac0d580ed003e0cdc830821b02fe179c35480c31f0a42e411986c102ea240448a82a503c207a41c48e26920324044e14971818a278c4b882710a06180411c81ab176a179c14c8a15942a03b24b8c271047225c45da829892e306ac11c860120c2179c07689710a0a285683280c292e346542e986a8920325c448049f79b260d4c6ca491580aa289c5148a1f122a288a152c68513ee01545028a271452288c1528a9693ef07744e9d12d12e736dc29f8da0806f179c146918907620edc01b86d103d207844e98e40806f19d4342899b04ea25cc0ee912d1c8235ac01b8db493e33e1419849eb8c02279617085971eaa0edc8c449e3818a14d44f0c4f11715277e7e882e093b302b44eac1e113a327441b0835b1f0527465158f8e939f38b41b08e28939700a40138002938b34dc69e83531a7126fe7b68f151ef126566d583531b5925ce69881dd1a691a166998d96885f368c1108d82818b10bc4d880c520460b8209ecd6106aa03e46ed40c5937e0b8c21789b1094a075414680c5096a0bac07981f503f207bc14b829d0e4218f40128043027a025616086c90d9e425c32590db00b2028404a8e191bf644e470d413d938a1a1409e46759b46370c29f8dba818b25cc07b89bf12e60b1433a86110a5e14a406280170036010c0248a470bae46c4217852f05d226544e3c5750d5126561d08993876612ea056c2c10d9e192c02c80a1015a39441ab8e4882a70d841ab8edc827b04f416086c90cde26544d080a302a503162f380ed050a031481f90650bbd25ce33a842f0a5e179c14c829d0bae0a140d2924b010e187c385c57506f20e82368c973132519d64df852f12de0cdc00f80ed053a07d417584b505c6075414689c50e1619d436882c0938b1b34160470b937e0b8c217896f010e0754146870b12e7192c36782c092df012c026829c8e1714bc1988383008214a40ea83370042007c07681d3053a07d44c9870b053a07d414c827908ce10bc4d880f3042a129414689a1043e029c1e7897312de22fa10fcdb11ade369c10f8d4c937f116c4c283cc936f265c18780a100b200b472549ab8bae45724d0cd2b1a6245e469645b38f9a2df42d98d3c933737646e7853f1b4d265e6ea8db30ece37724cacd511ae645e46b34993861e02847db80029323407403280e90539263e4c784b505d607d479682970bba176c1418cab07520c224c7c4ef0aea26361ff809b8646026a4c5c9dd0802100c19180e10e22291a034d0af00d20a724c3c32907b126160fa898382b60baa414c60102160b82269c15b1e0907ae0f581cb052e3e3414e410b8bce0a043bd82a1105103f608580fc8543176c26982a092ff0edc1dc91b692f708cc354497192e2120c417497199ea0f742fe897114dd24064908911122e213c2bd85f509863c9c79c872f12023b047c2818710d925de2628579198525ce2418475106125c62618317238a120c13f882492df14a4217891910da13142bc8bde91c3120c23a89e081fb3264673849501f9042e91f810b01f91b063bd90290502076c47086c091d30c5c1ee91c491c70d5c78548e184660b5246fc4f317fa0a5a469c089001614ea460c3b70611002e7e683ff001520a61fd85de8ddf3f340d68487890e0a72217c2670dde2db40cf842f0e411196597846482c71c4c0b188d31182237c41491c108f2271a46fcc2708f226da46acc77185e11cc61c48d388ee12144f189d52382276a460cb2d137d20a661b8bd9238230ba413c88709ab11dc446432f865e121426a481592e611e453b41638bde058c23c8477136d)) (q (ReplayFast.packedGroup 6 0x179c01782970bb6004404490290bae278a034c85508e6214a017c011011206b40178069016a15b482985cb045214da05ac011005e06b4044853480d300bc0d68011011214d40ad866c805f004401780ed00d209ac2b690b680d306ac0cd8beb05f6401c200845711a500be0cd80110bce01a4017856d0cda056c8298f610bae0864121829903fe16a2017c1ad00220224017813d016900be0088089035a02d40348179041e15cc1ec80110112186c0d69061047a08cc27b821b05c60a3423083ff0c1a1dec41480f30c42015435f83c1005e1b4410f8d3c87830f041e3890c805f00bc0ee89e8805f3a147168f7b005e3be2107c19b0022179c30f82eb0bae425414c831103ff0c8c538417980d206b4008808905d6056c0bc8d110a7505e6008813d88ae14ea076c069130502d620e853a80d300441358239035a022429d803da0ca4572013cd9d06c23e2a008c5e7004e185c0088069052e00f414e4081841e3e6a034d01d0023009c2f3817303fe01a4013808100222f5c24389ab00a614ca008c02700d2069c0d28197033e02d4008820d0b1502d6198833705f6159400f84d70b3a1572008c02700d202040d2819f01da004405a80ca81db0ec41a883b90a22007c2af80ed15d102d601386170bce117c30880b513e20d441408034816b179c0ff845f05d601a40d28bcd004e116c30884b30c2e179c05a854f0a962cd43bd8f10815b0b04367864b142a02b40508178816b185c2f383bd0a92165459a877b05c1004603481a7010214cc03489d3004e07fc175820d075212d41d681a5033e023c04083ab08ce0754171828d0c1a408c74182e10ef603b40ed80b50b92004416086c90d9e19bc325813d0ab2268467182a31ab60d546ac455986c60d740508e44827b04f4126cd9506aa364a09ec363014238a2008c6ef00220b0436486cf0cde192c1268dbf027a3722126c24d0142392a040c1ff00d2009c26885290a46117c040848720520a740fd88f10e42144c28680430196156480a83a90abd15662b39174810301a429480270a4606940cb819f146215640a6808094631344198833705f6043c00f859d842203b43bd45598ab201a40cf8197034a14a422f802701960ec426886170bce142c287855f166a34122acc069033e065c0d2802709a2148c294854108be13dc0ff8467041a023c1988593075a0ea41d5855f1a9615642e481d503da1bbc008824b0b3a093469f8d6114570a8c671424d86ae00b47868ff5028a09324e9c98303ff01a4013826d04ce274c5eb8487052e40a402985d10bb6084433981ff0a660f3422d82e10b2a127c78841ff8a52117c47880cb03de07fa339c3b10ce5274e0fa8068936f053447e49b3914e22dc24a88a886ff0dfc10582e0935714a48d846b58762142c2af409380a6308404946758662308408746738772157a2e0c5c11b320d8c7c345c186ca0d7c6c943899b3238b41878eb482eb18340ba83b905821b3436786b90c9626da0bad023003e040406590270712341c77482a31f3d01a603481748b3b3c1c0928ed8841f3f547718f17049604920bac0270bce05cc1078175004e14ec2438052841f05d4013848700a61ad429a417582ea009c14085e70ef6012407680c105aa2fbc10745698ac61aa22acc14d0b8226ca1b8cdc1217e372a0f4c371168905e601682a31bf905d60bc817508be14ec27881ad033a009c063853905d215040f482110ab107a628681e904472074241884e82eb179c0ba81cf89e22f320bac0270a6a168c0ba417985d6009c0368270804f15a4013803381ee0a72013c56917ae00cc013809584da149c8d840278ad240a42b48027079a15045188bd7042e1674019829d214e28a461a81cb03d22102013ca310ad22f5c10b859d00660b8c146845f08b61834292852b096a26ac14e8487039e1ddc2b585a70b5e1c8400d802513e20e040138869012a088a013c29d0e42009424382e3051a1b040bc802713a609d433a41e583ca19cc6c581df1eb107967be81e51e91289e6c58f6b06b63d92215c2e1076e10aa4e8c04b066d16762b4803305d6274414b42cf8b3a0b3c14b4569a03a15a24fbd05702b515a64fb80331462289c2a090650bce0a3423390310b5a15a429681ed136203cc5c5856b0b4e023426688f08ad3179c01989f71462289c2a09065145616b45c585690ad6169c6678537011a0cc42ee85d10bb60a048c4906111e20ec40f4884f1fc62132513c531144d28c6518803293ef27dc019845f08b614c42958611096628c44d58ccf0b4e0a047884a318bce15b44b48a2d9ec20b82515c033145316bc5c54a278a5641142e88cce9357117c29589ab199d288e8c98fd493ef288c14c85d713ee00ca511c0330d120a543368bf3199d287e42588fd056622822d8c5b11799287614b8a1b850646c2266c1d505c646f42b583311202133450a82a31c463b8a480ca1b1b3513366b082a3120106d602481710bbe145c26681b494373e241b08f9a942b07848b882bd0d9e192c0508e3106c238da28fc4f30a3d093e12782531b5127de29f82ea93e325fc17049d383ba07844e949eb93d636641ac8d9493d70d741b28f8e83d307a40ee81e11b6507a66cd81e91ef91bbe3778d9a802336cc7688fcb1fb2390c0f0801093b33dd41ab8f7693a3175c29fc5af0d51009e4ec8027005a) (ReplayFast.packedGroup 6 0x385204ac30b077e0eb404a82c10d921b4c337871d134201e427387350dfe0da41b5844f081a10446b1409585821b4c367871d0c960284044835d089e39542078dfe8113397c7178e05054626ca007d0c90c1a179c146845707fe18441ec877b221a046c007404f8782251c1e18906801f003c36882c10d961b24381866f1342087c1c38372805f002c008802f018e013c0298533052e0a0c14e80e917d617442ee90290c2e1aa42b3837f04221ad4184854b0a39013e005802f018e009c00881a70a6627742008011004e065c0d28beb003e277400586170bce11843548345178e0a540ed80c50612154c87a402f804e0754005861700220b8c146860d1e9e00bc14b9029053a0f3423385dd0bb60a0c074845707b22fac4d585a322ba07bc69382110ce61a7418481530d82152c05682a3122a093c34d9134805f004401381a5032e07d480382eb0802115c0ad40278016179c0b9802700160a74008802f0a76237c029402f80220a7407482970506176c2e885dd2052185c2f383cd005e0ffc02985a322ba14d45f5804f0762142c31c855e809f176c2ee83090a964652013c00b0bce05cc0058617004e15a429d4027804e004400586171992107422b84d2804f002c30b8567035a044a005c0110016009c14b829d0bae0a0c07486a917d6013c1918bfd0aea0254013829d0022002c14b804f17fa0ffc1e685d70d5203a41418beb064615d417c85db0ba2177401780878b4e475a027c0ed076a035c005802700220a74074829705062fac044804f03f6027c07683b10bae1aa42d780870bba100422b843905da40a410b85db0ba2119c1f9828d0a3a14cc26e820507620b8c1d98631020e029c4e0410782ca1c4a076c02700220a5c14e80e90bba0a0c5f590290bb6174418480b587720edc78840a78aaa058c307409f809e009c04481fb01ae004414b85d70d5216bc2ee840100160eac4c740898022035c01382970bba100422b85d7011228ec81485e7052e175c2ed85d10bba279429b408981ae004401382970bba100422b853b040a1f4a027c01101ae009c14b85dd0802175c14185d1205200bc0f782eb236212cc2868f10805f179c7cc40278022035c2f38193005e06940cb89dd17d6419401385310a4e16b40278403096e0a54885862d0c15013e0c9802f034a035c83280110bce16b482985a7032e2fac01382f905f61a2425983bc804f035c0088193005e069483290530d12065c5f589dd034e179c5e38401052a115c25984b50b4e149c01380550c16177c01a91a10779009e017819304da179c0cb8011001627740d280d7010e41945e382950d12100425a81ed0a4e414c2d384b308ae084c0d381d508ce166c25282e3051a009c1d891a115721b040a985df0546182c50a82d7138a093c1b8810700de05140bc80a71f2e427c35d9077071a099488c8fa0804f00bc0c9826d0bce065c008800b13ba069406b808720ca2f1c14a8689080212d40f6852720a6169c25982f70426069c0ea84670b361294171828d0b1240cc04485e9016a009c485894f1256232c49c895704fe19fa013c243004e0a8c161886b1056241407688bc804f0c3c0278027139e027c4df80a106c2192475f8f6f028e1a7a076c20102123aba05ac4a5046622c2044c01101ae2f1c14a800b032600bc34489dd080212cc2c4903304da179c0cb81a5010e419425a81ed20a6169c22b82f717d6084c0d381d508ce166c0bf84a505c60a3401a86310d82054c151820e805f002c0c9801101ae0224026802f016a013492d8087057d00be1ff802f167a0a62044c0d720c2064c00885e7011210042e785d50bb241148298a3b0b4e14dc2d6851d13ee12f2044c19301ae002c0088bc7052a038423385e708ae287c83081cf07f6115c07683a7060e419451d81b50a6e143c360808912d607fe151815394b2054c0ff4307a0ca16bc82942cf8efa121438d42bf8ad61f5a15ec2bd11fa17b447b409f9d863be47b98f7b1c5a050c04f42bd91f223d465088fc828b05140a38d4e841f10e410782330b7218a44b14027804e3e72119c2330487266c1a18685049e090c05982650d7a0f3a121c9731b5d08ce15e8a150d9e20544e7420f92c20afc36986cf0e1a192c107899b0686311c1e78b9314f202cc18f420f942a02844e741cf8b6225c20c9c0110326013405a800b0022064c02681cf041e262c2ba8b8a841f01340e785e72041073e1ff82990bae2c5c4c686a9064e15d20c9c0110016064c20085cf208a175435484f10a76262c2ba41938022035c00585e7039e115c5e383fb052a038407485e70a7614cc0cb8beb05420314832861f06120de42ba4179938a36c42d98d5f014a197a076d0f121c9035e07682970bae04f400880ed052e0a0c14e80e900162fac2eb80d717fa0c8c4e340d781da0a5c2ee801108020044076829705060a74074800b17d6176c2eb85dd0bce118430f817901ae14bc043870a82cb1b040568915138a07640b2830703261a3c34986cf0dda0afc1518a591abe0e3419041ffa156356a0bcc3d907220eac18440ed81da419409ec53f130502b636089d5015903ce0d3853281db261406bc00b09a5031683280c4816b06741938bea81131b040ee89d51b5a2df41a98daa805f01341ff80d680170044044802f059e02d400583cd0a71002e0058534816b))) (q (q (ReplayFast.packedGroup 6 0xcc4d3800b07ce179c4c5898d083e35ec07080f302f2145c14a803481e70d340da40158066269c00a8539134e002c079853b0ef20a5434140f3840a14ea00ac033134e00540798179840a14ca00ac0331316263400583e7036a0a84184837d002a2602019c0330016184c4da413d82f2079c0f08f4681af15d48ae4033936a260c01981f50016035c14e829701d20d2458b40d7936a064c4c18033027a002c1f381f50a660a7414b88df01d217442ed8053162e035c632419383260d3c00541b5854216f414282831955064e01989830326002c30481f5052e17741428622832700cc4c181f50066002c15085bd050a0a0c65586091a2a260c14e83ff03de1082019c033136905e66c481d91b3100ce09e8539130607ac09e817905320a74005853b035e00ca0bcc983001604f40bc82950d0614ea0bcc29701d2002c0f58033962e0a14019417586ae3d8a019c0ff006505960d6853a82c7161417041478c1231cc28e414592de2dc209fc81d08f2214a092c5c11201046e8408c9501fd045e5158e508227044c08b836306ca3f0a08bcdb106be36aa089ca231b65041e31986e281db2f840b040d78f7e007c1c040c792a20c5c48e40c587fe32ea05ac19d099202b66278a250045029e7e78e9906ae3a8204dc36106b63efa04acd471a9902061b088e28067174408b834d07762b22017d01d0065002e005802f203a0a72005c02f0016038c0324079a0520b82017c00b00f2025404d845b02ae00bc3bd82991ba204d2017c081012a00bc4be856f13bd00be005802f00f2020404a809b08b6038c05390c5015a08dc33440ad801601e404080950136116c07180a7052a055c2f3813721be0f4c25d8611095a0ecc1d040a7a18a055c6899029052e17742eb85db22ba374409b8209073a0e5446084ba813726345e44095801602042f3809502ae431405680e3014e026c4cc84f11845026e05680e3013502b68628157053a27bc64340a78016038c06e808100f202548628157005e179c04d82951332308c11c857500ce431422b861103ea43140ab813721be308c2ef8239159a0fc204dd0c502ae40a414b85d722ba349c6e88136812b002c03c845b01ce2f2431b858323d60a6486485d70d5243048c1408180f2002c2f3846102ae431422f80e7179204ec4b790650c3e2634693407980f20f3482285cb145e002c03c832b2046179c04084a705c1020603c9045079a00bc20e853503ea0bac2e88299001604cc3fc81ed03aa0cac073842705c60a3404083d902e9023e7718e231ac1021e073809a81030cc48b480e70d662f2c201407980f2002c043808109e60c946894081805e002c04390650a76262c19586a90aca0202043c02f001601e404384ef1715021e29d89a5066101e603c800b1f9a1d940439043087600bc0478a1f034e416c2918053205209e447c88bb11ee146c47d829f10d1023e03c80870196023c0d3905b2052174405a408f80f2002c2808087019600bc1a58538810f002c1959065005e0f647e3807980160cac00580790eca41943548565005e020631e800680f3002c195802f07b2002c29d85331a420d2c06589b6805f01e401780810a5601e4005802f0102021c1988089a0ca4742043c0e70c6e263414c853110f2496a040c00b08be11840738c8717e6011c4c6833505f2039c0ab813517e62ecc2f390c90102496c82c907e81032fcc0738c87008e0cd417f8bb322d2072c34085d70ba2021c829402f80f2002c5f9808101ce1acc017840281032fcc03c833120ca269a03cc07900162f2422d8a29218901e62f3817300160cac832872302c202044f8808100160cac83285e702e61c8c0b080790532174421540798102002c5e4832b084e419435485af05d6179c0b980790e46058461285a70b5a28ec0bf828d025a1ddc17a80890a4e0af40f684cc811314dc287842a81034194354856b0bce16b40058bc90656032c57e40798bce05cc005859b05c61dac1e6854117e6419435487230b5a16bc2d3856b208605844788079052e149c50d4079819614dc27b851303ca240413a8f5f1b7e3fb47e28fb904a602ac817402f8baa0fa40268027882a0cd2008c1db1cd5003e47d88eb078a23ca005c0111322179c0058173004e002c008802f12de003c03c829720520a742e8828316e22ff45f5853301020dfc0fd40818a66031c0f785930a3901e60088027005e003c05689dd080600bc4b78027033e0044005800f015a069c4c5808f032e2fac17c82fb003e277429984f708ce07d40f6817f018e075430b82e30bce0a3414a8da504c214242f4855f1a960bac0ad8713094a0c2c1f98095011212dc24480790102029c3be83c3027d029e76b862912a902066ec8d6f1abe3664129812480f302041b280a71dae01e2040c2cf010102261d6830b059e3b5c03c8088815b11841ff877b0ee6140c299400f805e0044007829d07fe0f32007c02f12de009c297801100163d3c19a82ed219227748b48c210a520e3c30681d50c2e14f41f982e3051a05fc0cf81ed03ea023c1758467001e411481185d1053245740ad84a505c2162416a854d012a027e47d88f711ea38e447f4095812a027c16086c90d9a19bc35c89a1132e338c4f582a32256357c3b38d64813f0b0436486cf0cde192c05080a7013e380a053c36506b6394a04fc38922f2) (ReplayFast.packedGroup 6 0x18140cf82810c32179c01a89e7058a40942ef84d1194a004201ac5e7000a067c14080ed006603a4070803504c100ce3bd819e802b005408d889e802b026c172815e800b00cc0cf877b2052065c1408ca50c3200542f380ed0bfe019c81990310182291c6d28f93000a129c166400587a600141d0409b96fa024e04d899480cf179c0838014806b0084523403381da00cc3958014806714cc598801581da00cc00a819f0ef6037481481a7032e05fc1408d2123d6179c29880ff03ee18642ff80352046074c198805508d611940888bcf023634741df86f70e5e18c43aa8c9c806700540cf91eb01250056076819f0ef640a40cb81a505023294008801500660b3430c85e70bfe2cd42a8861e80670a0430c85e701c2401c03385df0bfe03b200ac0330d4600cc0e785e7033e0a048148197194a1dec00881a702fe05cc4e189bd039638e400a41cf8bce067c1409029034a065c8038619194a1dec00880e100ce177c0d381732035051619e81448397312c24289f2836b48bc46e419f80160b620bcc56120a5024e01984da80db05e48cc82c50021014e1f786a0809f11dc49e4033801600cc0368076801f013c00740338066002c03b805301260c94280800b006601dc0298093065a069c10289e0812700cc0d390290125043e88590ba812700cc0d3800b00ee014c3808033034e002c03b8053066640d4087829b00960844049410f801601dc01981a700a60ccc81a84cb01da18542f385dd0ba225bc08740338066002c5f080768223307423a811082df130427e4033801600cc0da91eb033e05ba0dac033050203b48148197034a1dec30685e7036a03841308532836b002c0cf899c806703b400580770bce06ac338902b02de039c276829921c200ca0d6c489233d06ae005883908f2236c15888a8833f002c10680768337135c30a86050b2200d40f691608327302c37240b58aca02d20bdc87308fe207a0bcc2cd02f600420afcd771e560d84404404782be04d2019c033008e460a05ec32d017905be5e1846a80670a140198714828b130427d8d1909c101e60a2847b0dbe2d0c03c84aa828b051463e9144828f1fd4747909880a7069c0294145991242cc6424127824e0d641b28dcc824f37641ae8ff2823707fc360410f80a6158c6108126820f185c89e40f3907a11e449e40ed80160b7a019c281162e070401940b58c2e414a056c6c102a60a8c04fc8a308fa22aa043c83308fa20aa019c5db00662c5a03cc57d19b501862f9849880670df40874015989212144f6400b805e419400a800b0066431477985e7020e018403c80db0a75018600a803300163484030801f07da416c07f849b0692422a03cc5e7218a041c1384061802a00cc00584d91a42007c1f680ff09360d2483a843707a60ea42e6833118c900ce8328015001600cc39180790b0606b403085711f9a406414b8d1305f217448ae862280f300540058087208e00cc2f3900f0662180c04f8079003e006c1f6853518e60d348c483b518c9027e689819b03563432043c0330a7601e600a800b1a42067c65282670042007c1f686370ba205e2019c033002a3f1c2c18c16806700cc00a80ed016a00ce03c8015001600cc14c829701ba038c04f816100ce021c07185e70c060bac2ef812d02de08ba04fc01500660a6407180e701ba0a5c03c800b0bce021c3018cfb05d612b40998c5d22ba027c3fc85170a6a418420d82a5028d027e1f68f950bbe0e8426b8574810f179c29d8533144a3482019c2810bb617442ee85e70066279429a4033810e0a0c14082850bb6174413c85dd00f2005400582e30bce0754690801b02f205fc14a80330c1a33ec29482eb0872052408d863918ba064c1858331028a19d48ae8437073a12242508139020a02b404f80f309ce2f6c1e384af092e06d2079c2810e5a1cd436a86ff036a0f1c07940ad815a072c6688a9b19a62e9c2bc8c1a8397139c39690090e82072c5508ce5175608c466f41cb9c7241245bb41b5851a1b441b5419385c2176c2ee91ef0c820c220bcc9ab03f6188c2898532810f0a04142801501ce2f24043870882cb0f1c25740798a7e19a403c416391da23ac18d88f481e711ec1864079802a002c6898349052e17440059029053a177403c40ad99aa1b7c5d48a9f0fba338203cd081086e12841704033815a188a00ad0650bce00cc51d907f002a179c01982f700f203cc005925b02c501e600a807905d6046c019800b0bce0bdc14b85dd0ba23ac40a281638b564452079c01500f200cc2f3800b02ca067c2d680b5093610944d885610b1a46f205ac163001501e617480330bce005417b800b01e64452019c01500163bcc03c80b5002a002c0bc82eb023600cc3bd82990bba1744758864105c102b61a68532806700540bc807900163bcc14a80490066064c056853883273bcc29d403380920bac08d800b1de6069c0cb822f0a661824019417984e207d403cc079052e176c2e885dd205200540058ef30bce279429c4079802a002c03c8165852e17442ee829d05d62874840803380663ac203cc01505d240a414b85d1001644943ec849d00f103ce2289124816b067c0b24015a0ca00540058613139102b62f380b48067179c0198049052a065c28280ac8067144c0fd4015939200cc00589a7002a03cc29c834d05421c442de40f3802a)) (q (ReplayFast.packedGroup 6 0x46a40118f428073473412040238356008c0368039065602d421c8bfb03ee3eac5d781da80db17945678a4305c1011e53688a88073008c05a803903b62fec26e81f71f56053422691a8807306ac01185e517d202d426e804702ce00e2023c5e5060d00e60d580230bca2fa41028039016a07dc023859700da0c2c62689a280db3d541db860518ba0bbc10483090106176480381c90e0d011e0d585e517d208540fb84c30c1a2ef430789a319421dbc3ba830b02fe1d0c39f804700da020c099840701720f6c2e7817d0ec23c440dd828f0aee02ec91c406d8412173c8ed4047861606ac2f28be90c1a18b4104813308c2102201cc1ab004617945f48205016a464426e82eb008e095417f839d061a01b4048803902cf0a8413a91048123181c1f38d0880db0bac2838b010c5a18bc1db90fa807307dc5fd8bbd0c1e1dd432185a10af209c2011c1ab0046055c195843900720afc8dd82a5199609e201cc1ab00460cac21c90c504aa0b045fd81db07963cda015ce4f2319008e102829b004615ac1368091227e076c14381ab03b617ac26e816103ee23c48bd824080472fec011829b041a0b0c0ed402397f60a6c0fb80231f56076a011c1f70536008c18589a30be2091c60a82ba804706ac01582e902c208540fb84c30536137401c806d0c0e128460a820f0c82317417782090aee31941cf80830c3a0b5421b83ef0046091c3078ca103fe1dbc3ba817f05221d0c0b342478be217b445741ff8986183c650876f0eea05fc3a1824702cf1cfc0be9239037602ee27e8a5680db00ac0d58161042a07fc30684dd08ba01b430285971eaa317410483b700aa41e4065406d8c1a11740fb829b177a328417681ab02c22e54745403983fe07dc0d58161053613742e68c5d05de0824041812f0176040c01c806d177a268a05dc5cd0b8a176425082d517fd00e60fb829b0c1a040c22e806d177a328417680391d563a447458ea71cce39bc059824902ce0bc405d41ff83ee06ac0b0829b0c1a034c09982090bd21814303860f194211740ff876f02fe30a4123836e8413317417783a080570824106802b0616076c14d8f370ede1cbc27382e505db0a4416742e5848e0b3e6818ada841300ac185820903b607dc14d91a2841306ac015830b0c2a07dc14d804713460b942f8839d05760be430f402b841200ac10681db17f60a6c161d15904e20af626882c284e3316c57b420d8aca40f415e402b805608263448208805700ac0ed8bfb053617ac79b876d2012345c0fb402b83560584171811f0c1a1374175829b00aa00ac09d813504e207541068d6d08b241e412083171b7e3b64798831d1d35083660a82fb05d900ae26e8055053606ac171811f0c1a0814023846303aa0b9483c921f003a090416783171b7e3b64798802b1ebd07fe5de8d79048e07fa104c20908f608320ffc895177a183c3ba864303fd091e1568377048d07fe0ff85a10af22c0a186c63b02690c261d08133080d0c1e30384a10c820b5456442ef87662c3a12fc2ef04be1aec37542ff8ca204ea16ac0ff01920b5217dc4a10c8241b42e342f9894219042e342ed823a374402942e585ae3e02023d081008d0b5660a80528123172c04842c38b260b0a167c7c918fd0b0e2b2855685832ebc0d542bf82ae46ec1eb856b077646f20d8c1b101a10a86150888e854b0a9410242bd8aca16542ab42bb8bde229a152c56b07ae163c8de429f89062aa20d5c1ab053d0a8622688f0853f346c15684ce8537183422442878aca402c2bb83d52379083610682ad13f900ce361847f00650a0e024911301d509e650982b9140509d622191dc84cb130461d4261a3962222128c853049f11dc42642439212245c18988f482c70fdc0b142418d4a229211bc403150210c420041e589ba0792119d08d15a908be0029060843f0fa457c405180a21bc210bc19b0845084e0f6864e841f181c8e341e586360c544ba40e5802e03948c141b1823a2b2c8c340d182ae3cca04fc1b1013e06c406881e483d72abc23d8aa8836307ac0688bf3039601dc862832b04aa10e4107821308a222cc0d881f7114e228c45083450bde2ac42bc88ae8363076c0d888b08427072c06881eb17e611ac107c077065610e486282550be20ab444b8885110e183c1e18e4e80bb01741ef89d6841b28245544209a3aa28345004205940e0acc15c887e83ff2b8c23d8b0683ef30f444a41eb81a218fc156832e83cb0ab456941db8c1a43fa0e7c3af077612da0e5c563157d01fe03f80a0834f158c67840d180160342088c11d022100ee885803a834b30ac82a419b800a179c8b24197968e0ecc60441819566318a0b9c9ad1d8100ee0b8803a8223094460c410f80160382022c045133103b6002824081d300145d6824081c3001456c80d181a20aec90e40d1800a2fd2061ca3708f62902036c5db01a100d61f2903a806711cc4b6401191520abc46d40058bce00140cf828101da00440c08d21033e0a040768011006632940cf82810bce00140c086050c3201b426880c3148d00462f3819f0c3200140768605050200cc00882870bbe0374073810f07e23294070819f006a0582070c19f050200142f3819b205100d62f3819f0502001430286191f260084293902b00ce069c0cd803480cf40a40cf40359cd615d409883d307410046019800501da) (ReplayFast.packedGroup 6 0x2214011889711360b9c0cc83c3110d06f64428193113208c444881cb104e148c130829b0379072e44c8023112e08c44488ad30396133a0dec8931116008c44b889b111a2bcc1478afe8047008c1448023110e221444d8bf311220c841188893113217cc260867b0c261cb44458739067a14c427f887f037a210a190c8910462149444c42e78a42018444940898462022444c42cb858e0582118c60d0595058630680e0811322142f08161112614a442180890642221c5c7886304b20d1444783c70b4a1d543978c3f1e9e22520b0c5ff0112058444383150cf6411439a84390dfe11f4577888f1de6222a0b0c5e102c20c9c431416181120b9c7a7888f04362254118888108fe058441042e781122f944458fd10aca2254173873b0e5e3d34192432789aa2e3c4434089912e02242988321110d0c9665788888643064c0db847d195e223a165c4dd058e0382100c1a3036d072e44285e30ade098410087750c86072c67888950af62cc444d41cb80ba218c903859f11060f1c598888f1136072c0ab82cb112909864428439088a0984031888a848b0914131833d15c909e6262827909f50b3e070800b036d09a615788b4829f29344fd89f50316283a05dc0bb029d08c6118916f04d105ae03280f702d50b1e0158b78850f0f1c138424781c200ac45a4207850e24c20dbc20507ea226207fd1d1183e0cc2070c0e11a15032683c81b680a703fc06480528403183c2f8887e8087010c060813101d5022644b802390fe008c68583750a62210a011c08911320814011852d1121064e8f38888830f16bc8ae4027804e43da0c2c4c50b02330a0a7c8751122061442b40a785a6086202dc05b21ae053a04cc6e9074102462f084a6800f001c1904079840215ec16382070dba16dc3c48d16801309f40c58ec104021cb436a82c6800f0c9410d89c9182e002c16780790aca15ac2b78009030e31ec5ca8193089602440c5832d000e14a4053809880f3002c1678079065a001a03cc3270122002c1678c1713920c9410d8f4f22ba14a463d8161172a1854298852f00f2091c225432d855a2d9a193c00b059e00f415c8006830f305c19289c90aca15ac2b7800918f6064c2258ab504b2061c18f43258642272460b8a7d00ba0c94003802b08950c9653e8c17064741945614321933e0c841548b6686430b3c002831d81220abc5b342978bee170a122cb4b11d9054621e8fd280bb0174279815107521c5a02ec08500ba15c42f1861f0baa172c2e985d7048a439c14b831d003a31d409c425f914e214412f82af0016236218ec5e309ea186c2ef4287924e24a44818911125a0c5c1e1809c84bf2144155888a837f0ffc63a41b187f20cda0c6c0192261060e1d783bb097500d601a8177864229cc47e40358636002c442803511de3bcc3098746806b00d4294816f91420aac425403591f60c6c450827b055600d40b788f7109623cc297845700aa23d447688ff09820f7418e416f914223dc15582e302de131c297884a82df0aac0b7884b0a5e23d20b7c4c10bfa0aac13d8491242215f472b81b1063a455c3c1872d0ea60f741e283c90e6216fc68e85a102de062c0c681bf04bd00d6191902311f62284155827b08161e4c47b88ff0f2a212c2be82870a5e1e043c288f50e5e190c26081b10b7e34740bb831d067e060c0c683dd00690c8e82285cf204623ec45082ab064623dc47f884b0a5e100447a830b04110c8e476831b0646301c19589ae864723ec450827b0556408c1ee88ff063a1304191852f08ea2882191c31b180a0cac53743218636002c442431b86361d1218ec5f70e7a1e0c84c431b800a0c6c19d8a048637001418d82af10950c6e002833b142d0c36073843e860f289c8d7836506b236120dbc13b026e0304809403f807e16d20b6c16d036e001488341ab83564542180cad9000a342a17fc3a1226617ea145c2d1051505c6615817085f70bec433825d04ae21ea17dc25904ae239211cc23904ed0be61cd84bc85e3125420942ef923a10f449640af815e0d420b9c17306a10bb647f895d067a24c2172c3af23010b561db8e2a85870ebc8db42c18776198215fc6911d4a15f413142bb80ca010456042b590ba210412d88488243048477881211d2639b2152c75f06e20d6c1b08fde8543065411f4275892209d202ec32900b90a6e2288062851f40b48a8428791de23ec90888f684f32fe42a142758bea476474791c0843f128c7564199843e19940cc918a84e315f481c426d98420e8a0f1c853111a0ad446d41d983b2122c3938d7c83b3078c0ec81e71b2102ee05d88410312218a0b9c10d0601029e2bc8172812b029c04a424996aa40fc0804247831605ca0a3c4c1028d09062b2837b07a61a2a106c2e903f508260e485be83ff15ec48d862683ef0c54274867a83b72c244a441c99cae1cb20ddc4c1238905f60be82688363124421441aba19e16fa0bed20505cd059e7ad8f5d06b624520a6c3c70459030e40f848310d902ee0c59232817311fc41840b586f6156a048c0c308e611d451c4083909e11d4429406d88fe215201cc72f06ee1a3432a402b8016008e0d58023005643141338204805746a42398046804706ac26e8023040a01b4862832b1766095421c8bfb0106221c01c8451029a06c41e182d7005500e60118039010728f423b804680db)))) (q (q (q (ReplayFast.packedGroup 6 0x179c30a80ed005e093c3bf800503b209dc7e6829d017a0312076c00b004e03b422d8469021e17fc2f38615033a06bc2758ac481db043c138802681d30b641179028804f408c0874013805e009c0748007004e1cac087852b01d20cc400983bf0a4a408c15a800b000a179c30a8ef30d5225fc82085af03a2040c8db84b30029009e30a810f0bfe14ac0768027033d057e026821681db043c2ff82d5033e043c29290291d061dec0c88013077e408c15a800b0c2a057c17a811b01da043c65788a482bf043c811845508a6057a0c8c10f0bfe0b54087852b0bfe002c30a8191004e0b620c8c005021e149400983bf056a07441f9815f1de6040c08d8cf482bf043c811858508b505760f481e506262d320a5c2a31d9104f609e8dab03c23dd209ec1dd1635044e03682a31aae0d5c765406d93b23642009c0130bce18542d64013821e408c2928113076e0ad4036805f000a0744017811b027a114c295800b002504f6017810f056a408c036852502260edc02f800503a214ac0058615023603b46578013914a22b444f8317002503b622d80ed02ba052c0af40278bce0a04814896f2216009a036c191001606d40c88005063a043c811800520ba14940e8852b0bfe185407683f912d201b409e804d03350646087852b195e1cac1984013821e149415a800503a2044c1db80131fb6102c19e81031e2622ba089c10f001646dc2d389a905b1004e0878525076e166c00286211fb607447c3801307763fa2009c25309f2161c3a586f30d320d1c00981c7055e070a059c403000d024e04981130756063c3a640938c22024c05981911ea23d5c1ab83ab1ea50646002819101360a1c7bd81e100550a1e289905e832300140c081e1075641844ec40b38c22024c7799065000a36c46c084b11b6a28bc0c883ab02022c5412f40938126002c16a82de814b0c3c05980a51a7909c62298006845b17cc143403f807e0a5c462403f858209c416780891186232c12882dd11a211e423a8825117e115c17888c705ce062c11688cd007e0a2a116c2b70e5e1d5416e88d10af608b490383bf208622e2178d18b0baa1a1a173c17904a10b06160827085bb230c16e8297118a32bc12842cf800a002c167802a85bb11d445f42cf91720abc44e42c19e9e094215bcec1187e00ac002818b01110a5e23988c284e309c445e428b8a4a2322128c8cf04a22272138c4771185094615682b30112093e002802a84470aac297802a82f30c8c09f417784ca426209fc13f02ee3bcc437417782ee2a94436417788ae14a443b886504f605dc39685bf061634420bbc5f909820c14438413f80560aac43240bb81760c6c00583fc817705dc298803480d30014044402b80662184041802b195e01a201fc5810ad6115c1eb91b9056e12244dc4033810600ac2f0818100c6215c0198aab017600fc42e8e3910b2107422b885508fa3d3c426403f8066185c0bc80828067020c015861310a2018c42b885b0446211c09f8525006600fc42c413f80c61884015885b0446211c12791ad0bc2215c2ba8be9027d093e0318857098600ac2f0842d049e213442e90ad1e72212a111c06310ae130c041802b0c26214442285f704462104127885d1a2e1e041cc83e310a5093e8328cb284472114310802b00c6215c14b8185215a149442c41818106060418682508303088c036c00b0302217c40e806d00c611fc42a84570e4901b60058849103a0a2c036402b90be018c015885680c70b3c429824f00c62cc4430406380d2018c4288bf310ba17d4160884d0ade212c03582dd08ae0ca42908c9110a621640658495077e09c216ec063109e1484428884b087a2fcc42e8859067a15f417888528583018c4288bf310ba17d442583c3058209c4290885885831254429406380d22fcc42e808308a2018c219884b109a21841e182c110be148403088588583183416741518016022201fc251098217e42f0856b07ae00fc28a884b109e23a47b09065108e1aa413e8088807f0f5c2b58489027e05444af82c110c2163c5fb803e82a3115c427884b062e054418185be858318842f0856b1ec20f5c82182dc8517207417184850446213422b815912bd00ce387803283630bf40d840cd819a0a2a015c60d00550af6026851e81db12a407642b58a56015214dc8f505130f84144884a851f0fcc00342898a5a00d2132c4c10afa1e043c187850e5e1cc432185bf0fea0d4c2cf420b8766082c160426185f60ad2118c401000d08a6149827b116903864b1857912b900ae01580e0811302244488023904e2cc401141bd81c2064e4138089112215bc7e8802281130224011c199036e064c3098023112e06f41148c71111d08a60118897045206f41df889b111617d40c98515110a0f0c443889b1122008c44b819910861224249889303260af444a924520ca11bc05d4229837a0efc0c98023112e22141e383c3111e221c22b8515065219941db901d019506f644d8023112e06f41738890837b06644218023112e226c0de889315e6124a0dec1bd231e223a0dec601045106660de81990a52224a0ccc1bd0326184c44d85f3110a008c44b8199111e0f1c8338270833306f444281930046225c44d84570332224429488930462173c301840111160c2c3a74231837a08a61148192839715f413292050b3d06660c981bd08ae) (ReplayFast.packedGroup 6 0x23c14d801d0b9614bc27784f320ba414c195828d01de097c19e8d491cf6079c019408f811e137400e8049015e024a047c01d003e0c2c0248cfb011d02be14d8c0f1155024e67d804911de2d6c116848d16b1023e104829b16ba303c5ba406d80da024c00f406d8b361c9200ed023003a252c67d9023083a166c00f838f003a00d402483c712620cf42208fef075a2a2c7fa404b872e0f6200ec0af065633ec20e801f071e023c1468027204601b402582f501d600741768edf0546074c7c840afa08a173c146801f01260cac67d841d071e408c544848f046e071407b832b0b360f4c0e78241006a03840934093a08a172c586408fa04622da00fd0450b9e408c00f8093011e2dfc195840108d9024e2cd80350092007c8228093181e02bc05990450b96173c118840106561a1c66640b38b9e2dd4195840117a102be0bb80488127007c0248cfb012605dc5ae409399f614bc12f408f894a08c200fd0450b9e08c4146841d208a0124155808f003e009c2e7902319f60cac200809281570a8c2dd84168127166c01a828d01de00ac0818223015e07c4049833d124e081c71c818b02f1024e74082a31cc1023e00f8027208a173c20e902319f61004003832b01de02bc544806d85da3a8a00fc59b006a012401390450b9e10748118cfb012601b42bf857d0af202ac1a883ab0042007c00d812502020a8c0478faf080a2a22055c03500da031405580b309f2040405f8e950cc63a8a055c2e32002035405582ed05ea3522055c1ef03da032c0c7835d06ae02ac7d6914b1ebd035629a8cd71495032e0f681ef031e02ac06583631f4e452c7ad40cb9f66452c7b240c5806a0b8c06280b320020bb407480d51f6607440f681ef01963d92074cd4903a6006400e8fae81ab40041b1835d1f4e07440f681ef1eb6032e10e818e818b0a8c27c8edf1ab60d8c76940b38dde09341b1835d1f05024e01a83b9075e032a036c06d01263fdc7f683571bb9024e0498fe106ba370a049c35506c63732036c3510756008400f812502020a8c76d8eeb06be3b9a010c3510042074a024d0450b9e01241188151083a01b40598531018a02cc295853106160544013841d0126054420e82ab115d031653482ab13f1024e5088093149102ce20e80b307a2012482285cb20a6001a059c06d061601240a88027083a408c67d852f016603142398cb4818b031432a8473152103163969009018a062c54690ed1545031639b86c70e5a4024149827b16be43b45c440b396ee334454e809384f6062c839406d8616012482285e9083a408c67d80930a6214bc0068149018a01b466f8cdd03fe168c66d406da08a172c02480930a6203a467d9023083a003405980270b9e03b406a83c71d561104223806c81ab304c06a88ee81db328c06a8cec81d32b0c1ec40d588f643b424887870e52035447d8441043d03560a480d508062f9a06ac44102c903166688c9f19d233ac47a90ed092211043c3872902c902ce049852f0092054414690450b9610741a0846f11a9024e82285cb01b6107429a90450b9632ca024c151051a41142e585cf06560124049846f01b608da049c093208a173c024848f0802012c1958151051a107467d80eb003a3e94059852f071e08dc0b580c5129a04fc0c583070069031602490450b9e02cc1958151051a14bc11b84010b961da2059d0450b9e012420080930b9610742f083d10c3d024e82285cf00920cac0a8828d0b9614ac8e8823680cf14c4035404986561074033841d06560122033c48308ea276a024c9cd08f2317a013c049004e41142e880d305321074033826280db100c6294027804e41142e880d3053233ec0368093016614c40248a3505562b5a059ccfb012601b401390450ba2034c14c85cf2046100c56b8c59016614bc1558a348167315c477817718a1024e03680d3012614c429780b3006a41142e882990b9e10748118cfb067a03142478405111e128c833838f08823fd2062c33d15ce2b8c56e8c0f0852072c0d6888e8167034c82285cf01660a440498531006a034c82285cf08060cac297806d0ba20a642f4841d204620b415f81451ed1024e0368027208a174406982990b9e100c04482ab109d01b6049806c817b0c5c3a7409381260f74147832b07e6009c82285d101a60a642f4841d204633ec13d80d5055600ac298852f106a0afc12284c12235024e147832b19f601b406a882e80db41142e880d30532022201bc2ab10b9009e036803723d201b4024802680db0124033c32b000d01260698a64806f411406985cf080641142e880d305322aa42418036804f009c4c44037a08a174414c8979065607aa013d0450ba2034c14c829f01aa2292009c10f004e32bc2ff85e70c2a024c0338049052a067c0098b35059a13ac4bd816c802702f40498067052a012408785ff0bce009c7798caf0c2a05c400290af001603a408180130c42457406e8abb09e200dc6d28acd00aa3e14015813d02ba01b45d8825d018d02f6033800b002600142f382392055024e14e810f004e002c6578013000a05fc80e8181017602f413b82fb057a024a05ec10f004e002c65786151f0a2ec40028181055e11aa036c06d0226052a017c84b11f609645354027833e043c01780270bfe18540858006805f004c0028535005e160c003402f801600140e880270026)) (q (ReplayFast.packedGroup 6 0x189202ec16900ba09ac133853a806f019c473805b00de00dc0698a3f0ae601c432d80690bca3d841284071810a321a034c05b011209f40378a3f202200dc027896100d2254c261817f107a196c272893d0db204248718246806f05fc02d8089006e01c439b86c7045100de03982510c32019c473806f00b611bc48f88e102ae00dc692407380b602240bf804f12c201a44a984c301f501c60348953009e25840bf8e63121e0c5447e406f80b6022443e8069009e25844a9817f00de08a43628733056d01be02d806910fa254c03388e7009e258404480d300de196c766892f116a17f45dc83e3127901be0698c8700de0026004803e80df04548bf4069809e25845f9896500b601a443e806f007e06dc45a852312ee256a037c5e309e23d82034c05b0401013e027890f0aca185c829862a80cf016c658808880b7002c180403788de03bc0428c7e805f0e7409b813b018206fa000c78d00020ac43c6802f00b6002c01b405b800201261568068806f000401b82b3055a1ec201bc7b300020ae43e3402f800200bc3ef87cb056600143da402f80020ab43ef4001805e00dc00084790fd100be01782a90f1900be0178005006e06f2017c02f000211e43dd402f800211e415787e2800300dc00087af005e000401b87af05521eb2017c7ab000a1ea415787ac800300043f2803700021fb401787db000a09a43de402f806e000415487ec800300dc00082d901221f443fd84771019000601b807100ea01cc00085a30092457402d823500de3bfc01785a30092019a037c5a30092457411a85e1201e01c403983b107662d44036812f1dfa01cc0388efb00e201cc1d48f0106a61e52036c3a90975016e2f085a30092403c3ae805b0dfa0ec434b806f00e60ecc5a883a91c6238dc25b83530cee1fba033c457011d016e02d8d5d0b91016e2d1804907660ea428a808e809301bc03986190e9201244b38cf680931d248739083014e1d240dc807500e633f468f80f50766348a000c07500de01cc000874921d233dc68f90830752264a000c5e1006e0124009915d00023f1c2b2856b00ce2fa400982da80030004024877b053a0a641428110805f04bc89240018002012407380e322ba004c2f0807500de01cc07f84ef06620cdc2b28393073a019c71a8be90381000602480e722ba00140358001005e04c402d8093010201b42d78276812700143db84810f7102063c882570f1501b603a806f1c7638fc69a8357076238f202dc7f109021fba017c049000a01ac8ae807100de01cc0178e0b0b92383c696855321e60ec41378e091c2238341ab81df109500be000804901c6022a000c049000a01ac06e915d0026178403880751f8e374c2b2856b00ce2fa4000811d005e0e541308f02805f0014038806f026e17247078d2d1c1a12d41d88081005d00062b58dd3094a047c03a806f00da016c09684bd072239640008e4706c634ea036c13305f1016e038806f1c2e383c6968e0d06c600ba000c001012e01d40378e1f00b634ea024c06d1de60122033c07500de01cc3e287eb1032206c40b867d0dea1512024c04900ce45742f0806f00e6024c04e8bf30d0e158c29087a101561f9c40087ff0cfa1bd48f640ab80e611dc3f988071022204c19e85f90af209e204ec09d0fd6202c0558477101d02ae038807500de01cc19c88190cfa1aac407871f0cf211c42448ca7103502762f08be9013a1f9c15487e0813b11dc3f482a90fc5024e04e87c517d2024a04ec68701271f0423b87c280cf01bc03987910f161e3c32e86db0d6208ac33e879f17e61e92024c4570bc24574113879909021e2c3cb8687020e012201bc0370f4e007422b80670f164194047c5a30bc21d74807808f0fe2201440187f721861962047c07500e612043f787fd0a8e1ffa036c22722b9019e00e84570f32002c2f08067044e2f32033d06522ba12043cb85650d0e01263d1879f00de01cc1c540378f3a11cc3cd403384ce4324020909b032a009e0fd91b1003206c482a401f82ce24541b08174803b002c044801f208a173c200801d006623ec67d82ef003a00cc01b88fb0a5e007c146802700920cac07780668093007401980370a5e007c8118cfb0091019e0638e9a809323ec07e84a3018e3faa01bc033003a217415588b28067007c82285cf19f601240198401084d00ce0248037006606242958531003e0a3401390450b96173c19584011966019c07781b31cf235141b1816e809300dc01981890a5614c400f828d004e41142e585cf04620cac2008cb301de06cc73f40378a6200ac29582ab1159007e01b852b003e14c445682ab10ad00de024801f003a00dc2978950806f007401b4049803a22ca00fc01d003e22cc82285cb196633ec20e838f0a62417400f84dd051a41142e585e10366053c0e8804903b2212c2d68306809341142e58186803f0aac00f80338a6200aa00fc27b009213041858027003e469c271401f803a0aac42e84dd02fe062c43d90450b962b0c13390450b9e10741989169236203dc201401d8092007c185801d041233ec036852f124e00cc036852f003a125449a403380da00cc67d852f124d00ce024801d22a21e0c3988719006615f42cd90450bd200d4067833d01561fd2019c01d003e0c2c024808f006606ac0d6809c806722b467d9045004e012400f841d071e) (ReplayFast.packedGroup 6 0x5645b88a7115e22b445280bd1165004e24f80350a5e00d42ff80472046115422b80150026185402682d70a6214a401380550126010487b8053097501568db8015006a011c1da902308aa14c483a8457097609cc00083a101324334059405384e607ea026d023009a008a023c0af204500568118047203a02bc4bf80150c2a008c04085730002013623a8052802b011c30a807900e2011c30a84550bfe115c05380bb00aa013401a800d004e07d40818014809b0cc402691290ae609b202ac047034600d2023d02300aa127c30a80810ae6011c06d91b70bfe115430a834503060ebc1dc80a5013607e422b8331017607bc08d846a80ab17fc30a80b5047e2f9424f86f9236e115c1a28eed18220ebc03484bb05ae0b4c0ac8055027203dc059853480a7115c02988d6816b408c22b8be5006a41e4059c5ff0a52009c0fd401f81760edc00f80950522209a057c4b10585017641783e3104620bc41a883704f617f40dd402780ba009a034c05d00d102b602e815e81570174663403b80ba00ea053c05d02e1029602e8248813f01740e6409d80ba041a04dc05d0465025e02e84a68127017484d409180ba18e2047c05d201d020e02e905480f3017485c405b80ba177a019c08300f2016c2b78033010b01745164083813e016a040c05d0c3d01e602e81a700b7016c0b0407780ba199c10b405b80160b1a027c05d0c3e055c017404988ea008a023c05d1555008e011807711b500de2be84348047008c01b847d126500de01b801d08ae008c240891280470124482804702ae008c34480348047017401b8047004618841708be912fa24d2024c00700ba011c02484a71209012601b801d08a602ec4828f4f010200d4294853120ca2b0c0248621009e016c6548c8f196e05f465a4049927e24d40248b6f1746331466081851529012605d893f00160124041808516d62a4465f8b9f04f601e2042c26522a1020e01b801d08a62a2a024c0491559020659882e080ef01cc91682e30379012657d8a53112a2adc13f8078806f002403b88a90092004401b800b13fd01de00880090a3200149044075862a02ea023c073008e1b840de404780ea01cc02340758012007403a84571226120c4184075817224ca039c00500220602035c3610175019e1ad80ba80c70c5c05d405d8bce178c2f082cb0011015630a875c80a7004c3b840518aca165405a403380a201da013c615034a074a000c2d7003a0004259862f004e083c22d4027806a009c1338001003a019c2ff8071096614c402f852f00aa0edc1ec85e10026185402e8033104e01d474180ac804f019c01a85310a5e17841c2400180e20004013912f0a69009e038800100d607440f985e10c2a187c27881d900c5000600e81f300e217fc2f080130c2a14bc039800121361f3c013400180e207cc8db83af00ce14c41dc80730bfe14bc02a85e105c60a9402a809b03aa004c30a803f104e187c2ba821b00a6054c03a8e83212642e4360811b014a092c458820300021f3203ac1fb003e084c14881d70129014e30a8053049101ce03385310a5e07cc30a806520f2006400b801b04320a8406b40718a5200d2033c0670c0a0b5c5a384d10415019e038805100120074033827080e300d4038852f0a620074033843900aa003c7a1894312822494483833d062a18d433d407180a20022033c01d0966304202ed07900ca03940ad405180a2027c598805180260b1a01ac01100550006000805080230044044800b006a004c16f40118572004201ac1d5040a0224008c05d0022075401a85210c2a0aac0388caf00cd01c6455847d1662228a01ac2ab115a004402a902303aa18542f082ab006a1494457807108ae184c45588a703ee0bdc45140718a4a1854033403583aa14d40089023055600d44528457188100d623d83451155004601a8011094a0aac4508007055614ac4568011116e14944578613114e09d40fb88b11146185c8e8403580220aac01a88b7116601c429088ad03120534458847d1e9e228a038c03500220aac45988b7115e08b424688a8802307548af82ab002222ac00e82ab08ae34a2033c8a50902228c8e886870a69017615588b4802322a415581510021013e0098621009e0174310804f0c2a178432b82eb0c42013c29880710026019c26e81b303a201ac17481d910a501c63108525009d01a672d8c2b0431019e310866b009d017629881e28047013c49f801300ba008c57a405d809e24d411188a880b724fc0278cb90a5e2914009805b15f5013e027922d127e004c0c9404f80ce24fc009804f01120aac454404f927e004c0278abd14322c8c13d8070809f22a449f80131226013c13d827f00b9013e027847b1266020c779852900d101c60278bb70a522f143ab8bbf1de6001a034c9230eae24da033c06900cd01be22b801c80d324fc30a8069126611bc7944069995e24fa033c067127624fc438806f11b6096c0348caf126501be027801d08ae114c499892300d209644298529126e07dc0be89051e9e24e2034c04f078e062c49f85a50eaa1cbc35682b71a3a089449c893703fa065a033c93f0026022202ec2d7156d016e1558b6e809f24fc02a801305122b1a01bc2b9055a282a004c1db147e00dc03388e7009e258402d808901e6017443e806912a604540044069806e1a1c2e9893d0d6e))) (q (q (ReplayFast.packedGroup 6 0x832007c009003a000400a80070a520e3c1ff806f0d12003c043801911aa029418c40199d4239440948f34800f00240038fc1000201bc4c14007801201c400e8611001601bc00a8023006a14bc00383ad0112006416b8631007e15dc13e801a8033002403780150a620f64000815b001a14bc005801e800f000400382d70232002400382d700160054038897f007e022408180350a5e14c4010800100de056c8f7800d004a003c02882ff042a006417581d304aa00ea012c009006a002c00a8071000e25fc297806f0002056c00691ef05ae00fc04481030042008c012805105fe085400c82eb03a609540178033004d00960468121105620d403a805c800f002401180710002002c037801502e6001a010c035004200941728008804b002400e800b006e0034308802105ae00040c68071002a14bc141821120c60bd41fd804d00aa04341a8806f007a003c01691ef0052009201ec705001100de004800100de056a010c009000201bc0ad80350042008a014c0a700523b72016cf1319c63922014c1171f1d00961d08d3d0686369c6c4822110d5008600480710002002c006852f021a0054298835100de001c1ec801f9e9e022423989411296251c4398945031622ac20c8a96800f128c003802c800300d4004906520a6047c037801505c60754298852f000241e415d8fc1203a019401186951906025c16b82d307b2128c11f85750a7a001c0078fbd1cba1d447eb400180120074308852f00e2002c03780150112008416b803f04fa000431885770046006e2398943124a02941f189410982014a000c0090016022401082d7002a01c44bf81030a5e0754832801f00de0eb43178023007a101c1ed90dd026a0ba4000809d011e0854620801b054e11cc4a08945177221ca00dc025052200a400d8e831aa500a61718029006e3b1402c8e830c9a3adc75d80571d7900f60048021003a47bc1d6801f07f600f41848000807b00240388021003a18441fd804d05ae037c08e83ad001600fc00a897f0112040c297801f05d6003479982550122027401dc027003600ce01982a3006f00dc03580671da500de78980a71db900ce0198f13014e3e3a019c06b00ce3e0a00dc02f003602bc7848d5a804f009c456402f9b4e36646af80951add00860118009003a1844298906520a601c400f806f002a128c00380210bba0fac1fd809f005e025c016839b230500b60168dc11bae02bc6e5402d805a01ac0338fde805f0f640078dd7005b3f9c0538ff0804300240378015000e128c081853103aa01c400f811f05c6101c170809707b2003c6eb8ee51fce029c0168ff106da0ee40108f3d1ff63e74096813304a63c6472e81430135009e458886500560c7a00fc009007a0024027800900e20074308861b07fe0fe400583d10082007c00982e9004d00ae432818b1159009e09d802f0281007e004801d0c360ffc27780710c220fe40058077034208f42d1846f015604e4168803a8027004c8d84007800e2b844a54007892a001a00dcd590546364a003c48d124900160028006802f017c05280b4802b184c0044013810607ea002c009000a005c294801300de14c42978089002a006c133801f004d006e00a8005011201bc2978531002614a400b801b004f29bc013806309ce1cdc67a86c71375009e48e89191c72248200dc01500360014044806f0a5e14c400e80130a52005c00f85a320ca00340478599096a0cc453780691d3a3a644ac8e8c803f007c53740259cc235040338e64803f062c0614015803614bc0028531003a10e422a806f002614a40ab802b010a04d400f801500da0e9483a8b910aea008c1df855f097e02f44a8894d00c2255200dc52f000a14c4037801303aa0b8c25280ef230a274408f815700560324862808503ea07bc00a80990aea0e9406080430a7a03c4012801b00d2090a00dc01b1a6e368c6ba8d93085e028c058401b82aa3c9478d8c8b1c39005e05c8017006a00140198531003600d400280b9002e00cc00e84b50d4e14a42978026803700d400b80b9001214a400980051d4a098c2f9868905d60afc34882550eb1005e0698c8702ae00ac09a80450976006c82c801707a6022a00dc0d300aa006c0ab80bb190d006e02284b920ca006c22a80088037034c6438157008a12ec01580810736022c00d8017003200141df84b90872015409a80b9019a431400482550a52004c011852f0c220fc402d84bf017a25444a6803712a902f603484df0e6a1bfc05a847505da24740308918808b034c01a801fa0ca020400480050056321c00e90c5002a12c483c8045217a007a05dc2eb010208ec78240b980de002205ac367017502ce1b580ba815f0d4c05d40a786ae02ea052c33d017500de2f98036813700443ad40998056034204ac011228d024e00890da80f314c4004406989ba058a02fc3c701750156027800880a717e488d404f8a6200d2026c6150106074a023c013001100ce019865a801300cc0044015803a02ec30d806f02ae013c06483d3002900ae0d48034804f004c01a819908ae41d402340158976017c22a84570026009c1db8011002a00ac1628005033214bc2988529012a011e1318ea51ee21a441488e38802b0044015852f0a6214a41db801503a6046a013c3b708aa115c0098011005614bc2988529002a046c0f790c505bd) (ReplayFast.packedGroup 4 0xefc1ff82e3002e00644e580930c8e194c001829122c61f5408c8e0680070024009801d000e0ffc00783bf008200541d5806f001600d403c898707520f641c18103009646b401f80890002056c00b80191396024c32386530152000c095807c8033002400e800b011209f455c800707fe0c2c1f9843905c602cc37d86d70032000c6a28031059245dc03d876280330a446a980d91a5d005e00b8d710522350a00bc10307b20e0c0088017000639cc7388e75014201fc01582f30c8a062c3738951129a25dc1b9401780220a4470c8f1d1d66028405b86450cde03e41d68f20802701c4004400f806a003c004800100de05ea007c0090a62002400780010a5201bc009801b0012007400a806f0002001c185800b01120ca4308838f07f210e400b861505ae01dc00c8835106e20bc419818b014a017c7b140198012007401f80070652002c0448015071e0ffc037801f1282249c4a6805f014a006200fc00904fa007400383f90652185403b83ff0616062c32a81230e5a041436a82c8802f005461680390df6007c010893112ba005c4a54021831611fc71c8942803f062c41b8e39107d006e41d847f128d004e00383290012007400383f90c22010483280770a520ba4009400f80120074294800707f2003c02090650c2214bc056916903a6)) (q (ReplayFast.packedGroup 3 0x72400b4007800e248200cc01116ba0aa45754015802200545b0401796ca0aa4578401585522bb2000c00105bd004e00091088013408c004401180022362007c5290011003629780088017115c00440078002235c00582a915c62b7c0038adc80172d4c5a78b4d000f02940a340059de60022001c0010012235c0398ef30d5d000601a800500060004003908f0006001c000906508de0c42001c009000201bc001803502b60032001c009003a001c1fc806f001e00d403c898720ca000c30880768007002400e800b0026001c037800f006a010403c804b235a00fc00a810307b20e0c4c383a90002056c04480110756) (q (ReplayFast.packedGroup 1 0x1cc011808908e6004a000c03500f20034000800f000a002c023807300060124003400180120002001c0110032018c0014011802224a400a80190b7e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28735 : (runProg 6 (evenMask 217) (s28735,get4 s28735 0) p28735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h91 h94 h95 h100 h103 h109 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s28735 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4543,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,Z5081,Z1032,Z1032⟩,⟨(R Z2183 u110 110),(R (R Z5685 u100 100) u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3046 121),Z6911,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,(R (R Z4785 u12 12) u76 76),Z290,Z290⟩,⟨(R u121 Z1268 121),Z5273,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5783,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3469,Z7100,Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z4849 u12 12) u76 76),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u65 Z1700 65),Z5397,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2638 u52 52),Z6212,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3661,Z7338,Z3661,Z3661⟩⟩,⟨⟨Z871,Z4945,Z871,Z871⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5494 u91 91),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2836,Z6795,Z2836,Z2836⟩,⟨Z3882,Z7587,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4735 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z5130 u100 100) u109 109),Z1082,Z1082⟩,⟨Z2224,Z5714,Z2224,Z2224⟩,⟨Z3211,Z6941,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1344 28),Z5297,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u103 Z2444 103),Z5806,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3517,Z7153,Z3517,Z3517⟩⟩,⟨⟨Z653,(R (R Z4867 u12 12) u76 76),Z653,Z653⟩,⟨Z1737,(R Z5434 u91 91),Z1737,Z1737⟩,⟨(R u116 Z2694 116),Z6476,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3742,Z7408,Z3742,Z3742⟩⟩,⟨⟨Z902,(R Z4983 u109 109),Z902,Z902⟩,⟨(R Z1972 u110 110),(R Z5562 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6818,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4031 u12 12) u76 76),Z7635,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4751 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),(R Z5165 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2247,Z5737,Z2247,Z2247⟩,⟨Z3328,Z6987,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4817 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5352 u100 100),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u57 Z2509 57),(R Z5829 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7221,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4883 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1787 u39 39),(R (R Z5456 u91 91) u109 109),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6731,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3801,Z7490,Z3801,Z3801⟩⟩,⟨⟨Z938,Z5008,Z938,Z938⟩,⟨Z2041,(R Z5625 u109 109),Z2041,Z2041⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6860,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4211,Z7706,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4767 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1204,(R Z5213 u91 91),Z1204,Z1204⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5764 u109 109),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3386,Z7046,Z3386,Z3386⟩⟩,⟨⟨Z476,(R (R Z4833 u12 12) u76 76),Z476,Z476⟩,⟨(R u95 (R (R (R Z1605 u79 79) u87 87) u91 91) 95),Z5378,(R u95 (R (R (R Z1605 u79 79) u87 87) u91 91) 95),(R u95 (R (R (R Z1605 u79 79) u87 87) u91 91) 95)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5847,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3616,Z7278,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z4899 u12 12) u76 76),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1831,(R Z5478 u91 91),Z1831,Z1831⟩,⟨(R u126 Z2800 126),Z6760,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3835,Z7546,Z3835,Z3835⟩⟩,⟨⟨(R u28 Z978 28),(R Z5034 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u57 Z2091 57),(R (R Z5664 u100 100) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6885,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4327 u91 91),Z7802,(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1048,(R Z5092 u91 91),Z1048,Z1048⟩,⟨(R Z2188 u110 110),(R Z5689 u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3058 121),Z6919,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4789 u12 12) u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),(R Z5277 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,Z5787,Z2401,Z2401⟩,⟨Z3473,Z7112,Z3473,Z3473⟩⟩,⟨⟨Z609,(R (R Z4853 u12 12) u76 76),Z609,Z609⟩,⟨Z1706,Z5401,Z1706,Z1706⟩,⟨(R u116 Z2644 116),Z6270,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3689,Z7377,Z3689,Z3689⟩⟩,⟨⟨Z879,(R Z4956 u91 91),Z879,Z879⟩,⟨Z1931,(R Z5502 u91 91),Z1931,Z1931⟩,⟨(R Z2851 u39 39),Z6801,(R Z2851 u39 39),(R Z2851 u39 39)⟩,⟨Z3886,Z7608,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5137 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2232,Z5718,Z2232,Z2232⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6963,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4805 u12 12) u76 76) u91 91) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1395 28),(R Z5317 u91 91),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2463,(R Z5817 u109 109),Z2463,Z2463⟩,⟨Z3524,Z7162,Z3524,Z3524⟩⟩,⟨⟨Z663,(R (R Z4871 u12 12) u76 76),Z663,Z663⟩,⟨Z1755,(R Z5438 u91 91),Z1755,Z1755⟩,⟨(R u116 Z2701 116),Z6713,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3762,Z7438,Z3762,Z3762⟩⟩,⟨⟨Z906,(R Z4993 u100 100),Z906,Z906⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5569,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u116 Z2911 116),Z6828,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4051,Z7661,Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4755 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),Z5178,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,Z5745,Z2254,Z2254⟩,⟨Z3353,Z7011,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4821 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5356 u100 100),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2535 121),(R Z5834 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3581,Z7240,Z3581,Z3581⟩⟩,⟨⟨Z758,(R (R Z4887 u12 12) u76 76),Z758,Z758⟩,⟨(R u103 Z1802 103),(R (R Z5465 u91 91) u109 109),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2746,Z6741,Z2746,Z2746⟩,⟨Z3809,Z7497,Z3809,Z3809⟩⟩,⟨⟨Z947,(R Z5013 u109 109),Z947,Z947⟩,⟨Z2050,(R Z5629 u109 109),Z2050,Z2050⟩,⟨(R u121 Z2953 121),Z6865,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4259,Z7713,Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z4772 u12 12) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨Z1221,(R Z5217 u91 91),Z1221,Z1221⟩,⟨(R u46 Z2299 46),Z5768,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3413,Z7054,Z3413,Z3413⟩⟩,⟨⟨Z486,(R (R Z4837 u12 12) u76 76),Z486,Z486⟩,⟨(R u95 Z1640 95),(R Z5382 u109 109),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u116 Z2589 116),Z5854,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3632,Z7287,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4903 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1841 u52 52),(R (R Z5482 u91 91) u109 109),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u126 Z2809 126),Z6767,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3841,Z7554,Z3841,Z3841⟩⟩,⟨⟨(R u28 Z987 28),Z5040,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2117 121),(R Z5668 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3018,Z6889,Z3018,Z3018⟩,⟨(R Z4439 u109 109),Z7811,(R Z4439 u109 109),(R Z4439 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4635 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5097 u91 91),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2198,(R Z5698 u100 100),Z2198,Z2198⟩,⟨(R u116 Z3105 116),Z6925,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4793 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1302 28),(R Z5287 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2407,(R Z5792 u109 109),Z2407,Z2407⟩,⟨Z3495,Z7124,Z3495,Z3495⟩⟩,⟨⟨Z621,(R (R Z4859 u12 12) u76 76),Z621,Z621⟩,⟨Z1720,Z5408,Z1720,Z1720⟩,⟨(R u116 Z2648 116),Z6326,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3712,Z7384,Z3712,Z3712⟩⟩,⟨⟨Z887,(R Z4962 u91 91),Z887,Z887⟩,⟨Z1953,(R (R Z5524 u100 100) u109 109),Z1953,Z1953⟩,⟨Z2862,Z6807,Z2862,Z2862⟩,⟨(R (R Z3999 u12 12) u76 76),Z7614,(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,Z5143,Z1106,Z1106⟩,⟨Z2237,(R Z5728 u109 109),Z2237,Z2237⟩,⟨(R Z3258 u128 128),Z6974,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4809 u12 12) u76 76) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1401 28),(R Z5321 u91 91),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2485,(R Z5821 u109 109),Z2485,Z2485⟩,⟨Z3531,Z7182,Z3531,Z3531⟩⟩,⟨⟨Z683,(R (R Z4875 u12 12) u76 76),Z683,Z683⟩,⟨(R Z1759 u100 100),(R (R Z5445 u91 91) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2710 116),Z6718,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3778,Z7464,Z3778,Z3778⟩⟩,⟨⟨Z911,(R Z4998 u100 100),Z911,Z911⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5598,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2920,Z6834,Z2920,Z2920⟩,⟨Z4127,Z7668,Z4127,Z4127⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4759 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z5198,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2269,Z5755,Z2269,Z2269⟩,⟨Z3372,Z7017,Z3372,Z3372⟩⟩,⟨⟨Z436,(R (R Z4825 u12 12) u76 76),Z436,Z436⟩,⟨(R u95 Z1485 95),(R Z5365 u109 109),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u121 Z2544 121),Z5838,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3586,Z7244,Z3586,Z3586⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4891 u12 12) u76 76),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5469 u91 91),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2752,Z6749,Z2752,Z2752⟩,⟨Z3825,Z7514,Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z5018,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨(R Z2055 u39 39),Z5639,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2957 121),Z6871,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4275,Z7720,Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5248 u100 100),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R Z2321 u61 61),Z5772,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,Z7068,Z3425,Z3425⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u1 Z1666 1),Z5389,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2599 116),Z6006,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3644,Z7302,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z847 65),(R Z4922 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1893 u39 39),(R (R Z5486 u91 91) u109 109),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u126 Z2816 126),Z6779,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3860,Z7572,Z3860,Z3860⟩⟩,⟨⟨(R u116 Z1006 116),Z5053,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2131 u109 109),(R Z5673 u100 100),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4475 u100 100),Z7824,(R Z4475 u100 100),(R Z4475 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5119 u109 109),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2216,Z5710,Z2216,Z2216⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6932,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4797 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5291 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2426 u39 39),Z5799,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3501,Z7147,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z4863 u12 12) u76 76),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1728,(R Z5418 u91 91),Z1728,Z1728⟩,⟨Z2657,Z6428,Z2657,Z2657⟩,⟨Z3719,Z7389,Z3719,Z3719⟩⟩,⟨⟨Z894,Z4976,Z894,Z894⟩,⟨Z1963,Z5548,Z1963,Z1963⟩,⟨(R Z2873 u87 87),Z6813,(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨(R (R Z4011 u12 12) u76 76),Z7622,(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4747 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,Z5150,Z1115,Z1115⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨Z3321,Z6978,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4813 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1409 28),Z5335,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5825 u109 109),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3547,Z7209,Z3547,Z3547⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4879 u12 12) u76 76) u109 109),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1764 u100 100),(R (R Z5449 u91 91) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6724,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨Z3784,Z7476,Z3784,Z3784⟩⟩,⟨⟨Z916,(R Z5004 u109 109),Z916,Z916⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5611,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u57 Z2941 57),Z6856,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4151,Z7675,Z4151,Z4151⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4763 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1195,Z5206,Z1195,Z1195⟩,⟨(R Z2289 u100 100),Z5760,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3378,Z7023,Z3378,Z3378⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4829 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u95 (R (R (R Z1600 u79 79) u87 87) u91 91) 95),(R Z5374 u109 109),(R u95 (R (R (R Z1600 u79 79) u87 87) u91 91) 95),(R u95 (R (R (R Z1600 u79 79) u87 87) u91 91) 95)⟩,⟨(R u121 Z2551 121),Z5842,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,Z7268,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z4895 u12 12) u76 76),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1823,(R (R Z5473 u91 91) u109 109),Z1823,Z1823⟩,⟨Z2767,Z6756,Z2767,Z2767⟩,⟨Z3829,Z7518,Z3829,Z3829⟩⟩,⟨⟨(R u28 Z972 28),(R Z5030 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z5655 u100 100) u109 109),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u121 Z2961 121),Z6877,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4303,Z7727,Z4303,Z4303⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4780 u12 12) u76 76),Z267,Z267⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5778,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3443,Z7087,Z3443,Z3443⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4845 u12 12) u76 76) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5393 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6078,Z2632,Z2632⟩,⟨Z3651,Z7327,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),(R Z4937 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1898 103),(R Z5490 u91 91),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2826,Z6787,Z2826,Z2826⟩,⟨Z3868,Z7582,Z3868,Z3868⟩⟩,⟨⟨(R u116 Z1015 116),Z5068,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2164,(R (R Z5681 u100 100) u109 109),Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z6900,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4523 u109 109),Z7831,(R Z4523 u109 109),(R Z4523 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4567,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,Z5087,Z1038,Z1038⟩,⟨(R Z2185 u110 110),(R (R Z5686 u100 100) u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3047 121),Z6912,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z291,(R (R Z4786 u12 12) u76 76),Z291,Z291⟩,⟨(R u121 Z1270 121),Z5274,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5784,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3470,Z7101,Z3470,Z3470⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R (R Z4850 u12 12) u76 76),(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91)⟩,⟨(R u65 Z1701 65),Z5398,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z6244,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3663,Z7347,Z3663,Z3663⟩⟩,⟨⟨Z873,(R Z4953 u91 91),Z873,Z873⟩,⟨Z1924,(R Z5495 u91 91),Z1924,Z1924⟩,⟨(R Z2848 u39 39),Z6798,(R Z2848 u39 39),(R Z2848 u39 39)⟩,⟨Z3883,Z7605,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4736 u12 12) u76 76) u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1088,(R Z5132 u100 100),Z1088,Z1088⟩,⟨Z2225,Z5715,Z2225,Z2225⟩,⟨Z3228,Z6953,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1349 28),Z5306,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2450 u79 79) u109 109),Z5808,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3519,Z7154,Z3519,Z3519⟩⟩,⟨⟨Z654,(R (R (R Z4868 u12 12) u76 76) u109 109),Z654,Z654⟩,⟨Z1743,(R (R Z5435 u91 91) u109 109),Z1743,Z1743⟩,⟨(R u116 Z2696 116),Z6484,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3756,Z7417,Z3756,Z3756⟩⟩,⟨⟨Z903,Z4984,Z903,Z903⟩,⟨(R Z1974 u110 110),(R Z5563 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6821,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4035 u12 12) u76 76),Z7637,(R (R Z4035 u12 12) u76 76),(R (R Z4035 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4752 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R Z5168 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2248,Z5738,Z2248,Z2248⟩,⟨Z3335,Z6988,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z5353 u100 100),Z1447,Z1447⟩,⟨(R u57 Z2512 57),(R Z5830 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z7222,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4884 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1788 u39 39),(R Z5457 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6733,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3803,Z7493,Z3803,Z3803⟩⟩,⟨⟨Z940,Z5009,Z940,Z940⟩,⟨Z2042,(R Z5626 u109 109),Z2042,Z2042⟩,⟨(R u121 Z2949 121),Z6862,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4223 u109 109),Z7707,(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R Z4768 u12 12) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨Z1205,(R (R Z5214 u91 91) u109 109),Z1205,Z1205⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5765 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3388,Z7047,Z3388,Z3388⟩⟩,⟨⟨Z483,(R (R Z4834 u12 12) u76 76),Z483,Z483⟩,⟨Z1606,Z5379,Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),Z5848,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3617,Z7283,Z3617,Z3617⟩⟩,⟨⟨Z811,(R (R Z4900 u12 12) u76 76),Z811,Z811⟩,⟨Z1833,(R Z5479 u91 91),Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z6761,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3837,Z7547,Z3837,Z3837⟩⟩,⟨⟨(R u28 Z981 28),(R Z5035 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u57 Z2095 57),(R Z5665 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6886,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4339 u91 91) u109 109),Z7804,(R (R Z4339 u91 91) u109 109),(R (R Z4339 u91 91) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4599,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,(R (R Z5094 u91 91) u109 109),Z1049,Z1049⟩,⟨Z2189,(R Z5691 u100 100),Z2189,Z2189⟩,⟨(R Z3069 u91 91),Z6920,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4790 u12 12) u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1282 u91 91),Z5278,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2402,Z5788,Z2402,Z2402⟩,⟨Z3489,Z7114,Z3489,Z3489⟩⟩,⟨⟨Z611,(R (R Z4855 u12 12) u76 76),Z611,Z611⟩,⟨Z1712,Z5402,Z1712,Z1712⟩,⟨(R u116 Z2645 116),Z6272,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3691,Z7378,Z3691,Z3691⟩⟩,⟨⟨Z882,(R (R Z4958 u91 91) u109 109),Z882,Z882⟩,⟨(R u46 Z1935 46),(R Z5507 u91 91),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2853,Z6802,Z2853,Z2853⟩,⟨(R (R Z3983 u12 12) u76 76),Z7609,(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4740 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5138,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2233,(R Z5725 u109 109),Z2233,Z2233⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6965,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1396 28),(R Z5318 u91 91),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u46 Z2469 46),(R Z5818 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3527,Z7163,Z3527,Z3527⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4872 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1756,(R Z5440 u91 91),Z1756,Z1756⟩,⟨(R u116 Z2703 116),Z6714,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3763,Z7461,Z3763,Z3763⟩⟩,⟨⟨Z907,(R (R Z4994 u100 100) u109 109),Z907,Z907⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5571,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2914,Z6831,Z2914,Z2914⟩,⟨Z4059,Z7662,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z5189,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,Z5752,Z2256,Z2256⟩,⟨Z3355,Z7012,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4822 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5357 u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2538 121),(R Z5835 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3582,Z7241,Z3582,Z3582⟩⟩,⟨⟨Z774,(R (R Z4888 u12 12) u76 76),Z774,Z774⟩,⟨(R u103 Z1803 103),(R Z5466 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2748,Z6742,Z2748,Z2748⟩,⟨Z3821,Z7500,Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z5014,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨(R Z2052 u39 39),(R Z5630 u109 109),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2954 121),Z6866,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4263,Z7714,Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z4773 u12 12) u76 76),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1223,(R Z5235 u100 100),Z1223,Z1223⟩,⟨(R u46 Z2300 46),Z5769,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3415,Z7062,Z3415,Z3415⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5384,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2590 116),Z5856,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3639,Z7289,Z3639,Z3639⟩⟩,⟨⟨(R u65 Z840 65),(R Z4906 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1844 u52 52),(R (R Z5483 u91 91) u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2812 126),Z6768,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3854,Z7557,Z3854,Z3854⟩⟩,⟨⟨Z997,Z5041,Z997,Z997⟩,⟨(R u121 Z2119 121),(R Z5670 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3019 57),Z6890,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4447,Z7812,Z4447,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4639 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5101 u91 91),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2207,(R Z5701 u100 100),Z2207,Z2207⟩,⟨(R (R Z3120 u92 92) u128 128),Z6926,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4794 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5288 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2408,(R Z5793 u109 109),Z2408,Z2408⟩,⟨Z3496,Z7127,Z3496,Z3496⟩⟩,⟨⟨Z625,(R (R (R Z4860 u12 12) u76 76) u109 109),Z625,Z625⟩,⟨Z1723,Z5413,Z1723,Z1723⟩,⟨(R u116 Z2649 116),Z6328,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3713,Z7385,Z3713,Z3713⟩⟩,⟨⟨Z888,(R Z4963 u91 91),Z888,Z888⟩,⟨Z1956,Z5540,Z1956,Z1956⟩,⟨(R u103 Z2863 103),Z6810,(R u103 Z2863 103),(R u103 Z2863 103)⟩,⟨(R (R (R Z4001 u12 12) u76 76) u100 100),Z7618,(R (R (R Z4001 u12 12) u76 76) u100 100),(R (R (R Z4001 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4744 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,Z5145,Z1109,Z1109⟩,⟨Z2238,(R Z5729 u109 109),Z2238,Z2238⟩,⟨Z3317,Z6975,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1403 28),(R Z5326 u91 91),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2487,(R Z5822 u109 109),Z2487,Z2487⟩,⟨Z3534,Z7188,Z3534,Z3534⟩⟩,⟨⟨Z689,(R (R (R Z4876 u12 12) u76 76) u109 109),Z689,Z689⟩,⟨(R Z1760 u100 100),(R (R (R Z5446 u91 91) u100 100) u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6719,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3780,Z7468,Z3780,Z3780⟩⟩,⟨⟨Z912,(R Z5000 u100 100),Z912,Z912⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5600 u109 109),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u116 Z2923 116),Z6835,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R Z4131 u91 91),Z7669,(R Z4131 u91 91),(R Z4131 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5200 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2271,Z5756,Z2271,Z2271⟩,⟨Z3373,Z7018,Z3373,Z3373⟩⟩,⟨⟨Z440,(R (R (R Z4826 u12 12) u76 76) u100 100),Z440,Z440⟩,⟨(R u95 Z1487 95),Z5366,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u121 Z2547 121),Z5839,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3587,Z7265,Z3587,Z3587⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4892 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1819,(R Z5470 u91 91),Z1819,Z1819⟩,⟨Z2755,Z6750,Z2755,Z2755⟩,⟨Z3826,Z7515,Z3826,Z3826⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5019,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u103 Z2058 103),Z5642,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2958 121),Z6873,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4287,Z7722,Z4287,Z4287⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4777 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R Z5250 u100 100) u109 109),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5773,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3427,Z7075,Z3427,Z3427⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5390 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),Z6030,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3645,Z7314,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),Z4926,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1894 u39 39),(R (R Z5487 u91 91) u109 109),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z2818 126),Z6780,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3861,Z7573,Z3861,Z3861⟩⟩,⟨⟨Z1008,Z5056,Z1008,Z1008⟩,⟨Z2136,(R Z5678 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3029 57),Z6896,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4483 u100 100) u109 109),Z7826,(R (R Z4483 u100 100) u109 109),(R (R Z4483 u100 100) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z5127 u100 100),Z1076,Z1076⟩,⟨Z2217,Z5711,Z2217,Z2217⟩,⟨(R u126 Z3197 126),Z6933,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4798 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1339 u94 94),Z5292,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u103 Z2432 103),Z5800,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3503,Z7148,Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z4864 u12 12) u76 76),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1729,(R (R Z5419 u91 91) u100 100),Z1729,Z1729⟩,⟨Z2659,Z6468,Z2659,Z2659⟩,⟨Z3722,Z7403,Z3722,Z3722⟩⟩,⟨⟨Z895,Z4978,Z895,Z895⟩,⟨Z1966,Z5550,Z1966,Z1966⟩,⟨Z2878,Z6814,Z2878,Z2878⟩,⟨(R (R (R Z4019 u12 12) u76 76) u109 109),Z7623,(R (R (R Z4019 u12 12) u76 76) u109 109),(R (R (R Z4019 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4748 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,Z5151,Z1118,Z1118⟩,⟨Z2243,Z5734,Z2243,Z2243⟩,⟨Z3322,Z6984,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1412 28),Z5342,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5826 u109 109),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3550,Z7210,Z3550,Z3550⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4880 u12 12) u76 76) u109 109),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1765,(R (R Z5451 u91 91) u100 100),Z1765,Z1765⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6725,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,⟨Z3786,Z7478,Z3786,Z3786⟩⟩,⟨⟨Z917,Z5005,Z917,Z917⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5613,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4159 u109 109),Z7677,(R Z4159 u109 109),(R Z4159 u109 109)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4764 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1197,(R Z5209 u91 91),Z1197,Z1197⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5761 u109 109),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3382,Z7024,Z3382,Z3382⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4830 u12 12) u76 76) u109 109),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u95 (R (R Z1602 u79 79) u91 91) 95),Z5375,(R u95 (R (R Z1602 u79 79) u91 91) 95),(R u95 (R (R Z1602 u79 79) u91 91) 95)⟩,⟨Z2556,Z5843,Z2556,Z2556⟩,⟨Z3594,Z7271,Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z4896 u12 12) u76 76),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1825,(R Z5474 u91 91),Z1825,Z1825⟩,⟨Z2769,Z6757,Z2769,Z2769⟩,⟨Z3830,Z7539,Z3830,Z3830⟩⟩,⟨⟨Z973,(R Z5031 u109 109),Z973,Z973⟩,⟨Z2083,(R Z5656 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z6878,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4307,Z7798,Z4307,Z4307⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4781 u12 12) u76 76),Z268,Z268⟩,⟨(R u57 Z1239 57),Z5268,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5779,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3445,Z7088,Z3445,Z3445⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4846 u12 12) u76 76) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5394 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z6146,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3653,Z7335,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z856 65),Z4941,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 Z1900 103),(R Z5491 u91 91),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨Z2827,Z6788,Z2827,Z2827⟩,⟨Z3875,Z7583,Z3875,Z3875⟩⟩,⟨⟨(R Z1017 u92 92),(R Z5073 u91 91),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2166,(R (R Z5682 u100 100) u109 109),Z2166,Z2166⟩,⟨(R u57 Z3033 57),Z6902,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4527,Z7847,Z4527,Z4527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R (R Z5090 u91 91) u100 100),Z1046,Z1046⟩,⟨Z2186,(R Z5687 u100 100),Z2186,Z2186⟩,⟨(R u121 Z3055 121),Z6913,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z293,(R (R (R Z4787 u12 12) u76 76) u100 100),Z293,Z293⟩,⟨(R u121 Z1271 121),Z5275,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5785,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3471,Z7102,Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R (R Z4851 u12 12) u76 76) u109 109),Z599,Z599⟩,⟨(R u65 Z1703 65),Z5399,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),Z6248,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3670,Z7371,Z3670,Z3670⟩⟩,⟨⟨Z875,(R (R Z4954 u91 91) u100 100),Z875,Z875⟩,⟨Z1925,(R Z5496 u91 91),Z1925,Z1925⟩,⟨(R Z2849 u39 39),Z6799,(R Z2849 u39 39),(R Z2849 u39 39)⟩,⟨Z3884,Z7606,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4737 u12 12) u76 76),Z35,Z35⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5134 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2226,Z5716,Z2226,Z2226⟩,⟨(R (R Z3232 u61 61) u64 64),Z6955,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1350 28),Z5310,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2454,Z5810,Z2454,Z2454⟩,⟨Z3521,Z7158,Z3521,Z3521⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4869 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1744,(R Z5436 u91 91),Z1744,Z1744⟩,⟨(R u116 Z2697 116),Z6654,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3757,Z7426,Z3757,Z3757⟩⟩,⟨⟨Z904,(R Z4991 u100 100),Z904,Z904⟩,⟨(R Z1975 u110 110),(R Z5565 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6823,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4039 u12 12) u76 76),Z7639,(R (R Z4039 u12 12) u76 76),(R (R Z4039 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4753 u12 12) u76 76) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z5169 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2250,Z5740,Z2250,Z2250⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4819 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R Z5354 u100 100),Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R Z5832 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z7232,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4885 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u39 39),(R Z5458 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6734,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3805,Z7495,Z3805,Z3805⟩⟩,⟨⟨Z942,Z5010,Z942,Z942⟩,⟨Z2044,(R Z5627 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2951 121),Z6863,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4231,Z7708,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R Z4769 u12 12) u76 76) u91 91),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1207,(R Z5215 u91 91),Z1207,Z1207⟩,⟨(R u46 Z2296 46),(R Z5766 u109 109),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3390,Z7048,Z3390,Z3390⟩⟩,⟨⟨Z484,(R (R Z4835 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1623 28),Z5380,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5849,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3619,Z7284,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4901 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,(R Z5480 u91 91),Z1836,Z1836⟩,⟨(R u126 Z2806 126),Z6763,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3839,Z7548,Z3839,Z3839⟩⟩,⟨⟨Z982,Z5038,Z982,Z982⟩,⟨(R u57 Z2099 57),(R Z5666 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6887,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4363 u91 91),Z7808,(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4623 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1058,(R Z5095 u91 91),Z1058,Z1058⟩,⟨Z2194,(R Z5692 u100 100),Z2194,Z2194⟩,⟨Z3071,Z6921,Z3071,Z3071⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4791 u12 12) u76 76) u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1288,Z5280,Z1288,Z1288⟩,⟨Z2404,(R Z5789 u109 109),Z2404,Z2404⟩,⟨Z3491,Z7120,Z3491,Z3491⟩⟩,⟨⟨Z615,(R (R Z4856 u12 12) u76 76),Z615,Z615⟩,⟨Z1715,Z5403,Z1715,Z1715⟩,⟨(R u116 Z2646 116),Z6292,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3696,Z7379,Z3696,Z3696⟩⟩,⟨⟨Z884,(R Z4960 u91 91),Z884,Z884⟩,⟨Z1937,Z5511,Z1937,Z1937⟩,⟨(R u103 Z2854 103),Z6805,(R u103 Z2854 103),(R u103 Z2854 103)⟩,⟨(R (R (R Z3991 u12 12) u76 76) u91 91),Z7612,(R (R (R Z3991 u12 12) u76 76) u91 91),(R (R (R Z3991 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4741 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5139,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2235,(R Z5726 u109 109),Z2235,Z2235⟩,⟨(R u95 Z3256 95),Z6966,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1398 28),(R (R Z5319 u91 91) u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2472,(R Z5819 u109 109),Z2472,Z2472⟩,⟨Z3528,Z7167,Z3528,Z3528⟩⟩,⟨⟨Z679,(R (R Z4873 u12 12) u76 76),Z679,Z679⟩,⟨Z1757,(R (R Z5443 u91 91) u100 100),Z1757,Z1757⟩,⟨(R u116 Z2705 116),Z6715,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3775,Z7462,Z3775,Z3775⟩⟩,⟨⟨Z908,(R Z4995 u100 100),Z908,Z908⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5588 u100 100),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u116 Z2916 116),Z6832,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R Z4063 u91 91),Z7663,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4757 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5193 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2259,(R Z5753 u109 109),Z2259,Z2259⟩,⟨Z3357,Z7015,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4823 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5361 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z5836 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3583,Z7242,Z3583,Z3583⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4889 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1805,(R Z5467 u91 91),Z1805,Z1805⟩,⟨Z2749,Z6743,Z2749,Z2749⟩,⟨Z3823,Z7506,Z3823,Z3823⟩⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5016,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z2053 u39 39),(R Z5631 u109 109),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2955 121),Z6868,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4267 u100 100),Z7718,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4774 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1226,Z5237,Z1226,Z1226⟩,⟨(R u46 Z2304 46),Z5770,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3418,Z7063,Z3418,Z3418⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1659,Z5387,Z1659,Z1659⟩,⟨Z2596,Z5867,Z2596,Z2596⟩,⟨Z3641,Z7293,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z843 65),(R Z4913 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R Z5484 u91 91) u109 109),Z1871,Z1871⟩,⟨(R u126 Z2813 126),Z6773,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3858,Z7567,Z3858,Z3858⟩⟩,⟨⟨(R u116 Z1000 116),Z5049,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u121 Z2123 121),(R Z5671 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4463,Z7814,Z4463,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4645 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5103 u100 100),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2210,(R Z5704 u100 100),Z2210,Z2210⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6927,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4795 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1322,(R Z5289 u109 109),Z1322,Z1322⟩,⟨Z2413,(R Z5795 u109 109),Z2413,Z2413⟩,⟨Z3498,Z7145,Z3498,Z3498⟩⟩,⟨⟨Z631,(R (R Z4861 u12 12) u76 76),Z631,Z631⟩,⟨Z1724,Z5415,Z1724,Z1724⟩,⟨Z2652,Z6378,Z2652,Z2652⟩,⟨Z3716,Z7387,Z3716,Z3716⟩⟩,⟨⟨Z891,(R Z4965 u91 91),Z891,Z891⟩,⟨Z1960,(R Z5543 u109 109),Z1960,Z1960⟩,⟨(R u103 Z2865 103),Z6811,(R u103 Z2865 103),(R u103 Z2865 103)⟩,⟨(R (R (R Z4003 u12 12) u76 76) u100 100),Z7619,(R (R (R Z4003 u12 12) u76 76) u100 100),(R (R (R Z4003 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4745 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1112,Z5148,Z1112,Z1112⟩,⟨Z2239,(R Z5730 u109 109),Z2239,Z2239⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨Z387,(R (R (R Z4811 u12 12) u76 76) u91 91),Z387,Z387⟩,⟨(R u28 Z1405 28),(R Z5328 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2498,(R Z5823 u109 109),Z2498,Z2498⟩,⟨Z3545,Z7196,Z3545,Z3545⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4877 u12 12) u76 76) u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1761 u100 100),(R (R Z5447 u91 91) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6720,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨Z3782,Z7469,Z3782,Z3782⟩⟩,⟨⟨Z913,Z5002,Z913,Z913⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5608,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R Z2928 u128 128),Z6836,(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨Z4139,Z7673,Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4761 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z5201,Z1182,Z1182⟩,⟨Z2274,Z5757,Z2274,Z2274⟩,⟨Z3375,Z7019,Z3375,Z3375⟩⟩,⟨⟨Z459,(R (R Z4827 u12 12) u76 76),Z459,Z459⟩,⟨(R Z1498 u94 94),Z5371,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2548 121),Z5840,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7266,Z3589,Z3589⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4893 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1820,(R Z5471 u91 91),Z1820,Z1820⟩,⟨Z2761,Z6752,Z2761,Z2761⟩,⟨Z3827,Z7516,Z3827,Z3827⟩⟩,⟨⟨Z970,(R Z5021 u109 109),Z970,Z970⟩,⟨(R u103 Z2059 103),Z5649,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2959 121),Z6874,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4291,Z7723,Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4778 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u72 72) u87 87),(R Z5251 u100 100),(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5775,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3428,Z7076,Z3428,Z3428⟩⟩,⟨⟨Z493,(R (R (R Z4843 u12 12) u76 76) u100 100),Z493,Z493⟩,⟨(R u1 Z1674 1),(R Z5391 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,Z6032,Z2611,Z2611⟩,⟨Z3647,Z7321,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),Z4934,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u39 39),(R Z5488 u91 91),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z2821,Z6785,Z2821,Z2821⟩,⟨Z3862,Z7580,Z3862,Z3862⟩⟩,⟨⟨(R u116 Z1009 116),(R Z5058 u91 91),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u46 Z2154 46),(R Z5679 u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3030 57),Z6897,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4491 u100 100),Z7827,(R Z4491 u100 100),(R Z4491 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4733 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5128 u100 100),Z1077,Z1077⟩,⟨Z2222,Z5712,Z2222,Z2222⟩,⟨(R u126 Z3204 126),Z6938,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5293,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2433,Z5801,Z2433,Z2433⟩,⟨Z3505,Z7151,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z4865 u12 12) u76 76),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1734,(R Z5432 u91 91),Z1734,Z1734⟩,⟨Z2665,Z6470,Z2665,Z2665⟩,⟨Z3732,Z7404,Z3732,Z3732⟩⟩,⟨⟨Z899,Z4980,Z899,Z899⟩,⟨Z1969,(R Z5559 u109 109),Z1969,Z1969⟩,⟨Z2888,Z6815,Z2888,Z2888⟩,⟨(R (R Z4023 u12 12) u76 76),Z7624,(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4749 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,Z5153,Z1121,Z1121⟩,⟨Z2244,Z5735,Z2244,Z2244⟩,⟨Z3326,Z6985,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4815 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5344 u109 109),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5827 u109 109),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3551,Z7214,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R (R Z5452 u91 91) u100 100),Z1773,Z1773⟩,⟨Z2719,Z6726,Z2719,Z2719⟩,⟨Z3787,Z7480,Z3787,Z3787⟩⟩,⟨⟨Z926,Z5006,Z926,Z926⟩,⟨(R u103 Z2024 103),Z5615,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2946 57),Z6858,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4183,Z7679,Z4183,Z4183⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4765 u12 12) u76 76),Z164,Z164⟩,⟨Z1200,(R (R Z5210 u91 91) u100 100),Z1200,Z1200⟩,⟨(R Z2291 u76 76),(R Z5762 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3384,Z7028,Z3384,Z3384⟩⟩,⟨⟨Z472,(R (R Z4831 u12 12) u76 76),Z472,Z472⟩,⟨(R u95 (R (R Z1603 u79 79) u87 87) 95),Z5376,(R u95 (R (R Z1603 u79 79) u87 87) 95),(R u95 (R (R Z1603 u79 79) u87 87) 95)⟩,⟨Z2560,Z5844,Z2560,Z2560⟩,⟨Z3596,Z7273,Z3596,Z3596⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4897 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1827,(R Z5475 u91 91),Z1827,Z1827⟩,⟨Z2770,Z6758,Z2770,Z2770⟩,⟨Z3832,Z7541,Z3832,Z3832⟩⟩,⟨⟨(R u28 Z975 28),(R Z5032 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u57 Z2086 57),(R Z5661 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6880,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4311,Z7799,Z4311,Z4311⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4782 u12 12) u76 76),Z269,Z269⟩,⟨(R u57 Z1242 57),(R Z5269 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5780,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3446,Z7089,Z3446,Z3446⟩⟩,⟨⟨Z519,(R (R (R Z4847 u12 12) u76 76) u100 100),Z519,Z519⟩,⟨(R u65 Z1694 65),(R Z5395 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),Z6188,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3656,Z7336,Z3656,Z3656⟩⟩,⟨⟨Z859,Z4942,Z859,Z859⟩,⟨Z1903,(R Z5492 u91 91),Z1903,Z1903⟩,⟨Z2830,Z6793,Z2830,Z2830⟩,⟨Z3880,Z7584,Z3880,Z3880⟩⟩,⟨⟨Z1023,Z5078,Z1023,Z1023⟩,⟨Z2171,(R (R Z5683 u100 100) u109 109),Z2171,Z2171⟩,⟨(R u57 Z3034 57),Z6909,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4591 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1047,(R Z5091 u91 91),Z1047,Z1047⟩,⟨(R Z2187 u110 110),(R Z5688 u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3056 121),Z6918,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4788 u12 12) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),Z5276,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2370 46),Z5786,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3472,Z7107,Z3472,Z3472⟩⟩,⟨⟨Z602,(R (R Z4852 u12 12) u76 76),Z602,Z602⟩,⟨(R u65 Z1704 65),Z5400,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),Z6268,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3671,Z7373,Z3671,Z3671⟩⟩,⟨⟨Z877,(R Z4955 u91 91),Z877,Z877⟩,⟨Z1928,(R Z5498 u91 91),Z1928,Z1928⟩,⟨(R Z2850 u39 39),Z6800,(R Z2850 u39 39),(R Z2850 u39 39)⟩,⟨Z3885,Z7607,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4738 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1099 u54 54),(R Z5135 u100 100),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2230,(R Z5717 u109 109),Z2230,Z2230⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6960,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1351 28),(R (R Z5315 u91 91) u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2459,Z5815,Z2459,Z2459⟩,⟨Z3522,Z7159,Z3522,Z3522⟩⟩,⟨⟨Z657,(R (R Z4870 u12 12) u76 76),Z657,Z657⟩,⟨Z1746,(R Z5437 u91 91),Z1746,Z1746⟩,⟨(R u116 Z2699 116),Z6662,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3761,Z7428,Z3761,Z3761⟩⟩,⟨⟨Z905,(R Z4992 u100 100),Z905,Z905⟩,⟨(R Z1976 u110 110),Z5566,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u116 Z2905 116),Z6824,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R (R Z4043 u12 12) u76 76),Z7660,(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4754 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R Z5170 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2253,Z5741,Z2253,Z2253⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4820 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5355 u100 100) u109 109),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2521 57),(R Z5833 u109 109),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,Z7234,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4886 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u39 39),(R Z5464 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6740,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3806,Z7496,Z3806,Z3806⟩⟩,⟨⟨Z943,Z5011,Z943,Z943⟩,⟨Z2047,(R Z5628 u109 109),Z2047,Z2047⟩,⟨(R u121 Z2952 121),Z6864,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4255 u91 91),Z7712,(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z4771 u12 12) u76 76),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1219,(R Z5216 u91 91),Z1219,Z1219⟩,⟨(R u46 Z2297 46),(R Z5767 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3412,Z7049,Z3412,Z3412⟩⟩,⟨⟨Z485,(R (R Z4836 u12 12) u76 76),Z485,Z485⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5381,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5851,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3620,Z7286,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4902 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u52 52),(R (R Z5481 u91 91) u109 109),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2807 126),Z6764,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3840,Z7552,Z3840,Z3840⟩⟩,⟨⟨(R u28 Z984 28),Z5039,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2112 121),(R Z5667 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6888,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4427,Z7809,Z4427,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4627 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1067,(R Z5096 u91 91),Z1067,Z1067⟩,⟨Z2196,(R Z5697 u100 100),Z2196,Z2196⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6924,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4792 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1290 28),(R Z5285 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2405,(R Z5790 u109 109),Z2405,Z2405⟩,⟨Z3493,Z7122,Z3493,Z3493⟩⟩,⟨⟨Z620,(R (R Z4857 u12 12) u76 76),Z620,Z620⟩,⟨Z1717,Z5407,Z1717,Z1717⟩,⟨(R u116 Z2647 116),Z6304,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3708,Z7383,Z3708,Z3708⟩⟩,⟨⟨Z885,(R Z4961 u91 91),Z885,Z885⟩,⟨(R Z1947 u54 54),(R Z5522 u100 100),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u103 Z2859 103),Z6806,(R u103 Z2859 103),(R u103 Z2859 103)⟩,⟨(R (R Z3995 u12 12) u76 76),Z7613,(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4742 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z5142,Z1103,Z1103⟩,⟨Z2236,(R Z5727 u109 109),Z2236,Z2236⟩,⟨(R u95 Z3257 95),Z6967,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1399 28),(R Z5320 u91 91),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2479 u64 64),(R Z5820 u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3530,Z7176,Z3530,Z3530⟩⟩,⟨⟨Z680,(R (R Z4874 u12 12) u76 76),Z680,Z680⟩,⟨Z1758,(R (R Z5444 u91 91) u100 100),Z1758,Z1758⟩,⟨(R u116 Z2707 116),Z6717,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3776,Z7463,Z3776,Z3776⟩⟩,⟨⟨Z910,(R Z4997 u100 100),Z910,Z910⟩,⟨(R u103 (R u71 Z2013 71) 103),(R (R Z5590 u100 100) u109 109),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u116 Z2917 116),Z6833,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4071,Z7667,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4758 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5196 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2265 u12 12),Z5754,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3359,Z7016,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4824 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1484 95),Z5363,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u121 Z2542 121),(R Z5837 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3585,Z7243,Z3585,Z3585⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4890 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u103 Z1808 103),(R Z5468 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2751,Z6748,Z2751,Z2751⟩,⟨Z3824,Z7508,Z3824,Z3824⟩⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z5017,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R Z2054 u39 39),Z5632,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z2956 121),Z6869,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4271,Z7719,Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4775 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1229 u72 72) u87 87),(R Z5247 u100 100),(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2310,Z5771,Z2310,Z2310⟩,⟨Z3422,Z7064,Z3422,Z3422⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4840 u12 12) u76 76) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u1 Z1663 1),Z5388,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2598 116),Z5868,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3642,Z7301,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z845 65),Z4914,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R (R Z5485 u91 91) u109 109),Z1879,Z1879⟩,⟨(R u126 Z2815 126),Z6774,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3859,Z7570,Z3859,Z3859⟩⟩,⟨⟨(R u116 Z1003 116),Z5051,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u121 Z2125 121),(R (R Z5672 u100 100) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4471 u100 100),Z7823,(R Z4471 u100 100),(R Z4471 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4679,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u69 69),(R Z5115 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2215,(R Z5709 u109 109),Z2215,Z2215⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6928,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4796 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5290 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2417,Z5796,Z2417,Z2417⟩,⟨Z3500,Z7146,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z4862 u12 12) u76 76),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1726,Z5417,Z1726,Z1726⟩,⟨Z2655,Z6426,Z2655,Z2655⟩,⟨Z3718,Z7388,Z3718,Z3718⟩⟩,⟨⟨Z892,Z4975,Z892,Z892⟩,⟨Z1962,Z5544,Z1962,Z1962⟩,⟨(R u103 Z2868 103),Z6812,(R u103 Z2868 103),(R u103 Z2868 103)⟩,⟨(R (R Z4007 u12 12) u76 76),Z7620,(R (R Z4007 u12 12) u76 76),(R (R Z4007 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4746 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5149 u109 109),Z1114,Z1114⟩,⟨Z2241,(R Z5731 u109 109),Z2241,Z2241⟩,⟨Z3319,Z6977,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1407 28),(R Z5332 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5824 u109 109),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3546,Z7204,Z3546,Z3546⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4878 u12 12) u76 76) u109 109),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1762 u100 100),(R (R Z5448 u91 91) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6723,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,⟨Z3783,Z7474,Z3783,Z3783⟩⟩,⟨⟨Z915,Z5003,Z915,Z915⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z5609 u109 109),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u57 Z2939 57),Z6838,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4147,Z7674,Z4147,Z4147⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4762 u12 12) u76 76),Z141,Z141⟩,⟨Z1193,Z5203,Z1193,Z1193⟩,⟨Z2280,Z5758,Z2280,Z2280⟩,⟨Z3376,Z7022,Z3376,Z3376⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4828 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u95 Z1583 95),Z5373,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u121 Z2550 121),Z5841,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z7267,Z3591,Z3591⟩⟩,⟨⟨Z800,(R (R Z4894 u12 12) u76 76),Z800,Z800⟩,⟨Z1822,(R Z5472 u91 91),Z1822,Z1822⟩,⟨Z2766,Z6753,Z2766,Z2766⟩,⟨Z3828,Z7517,Z3828,Z3828⟩⟩,⟨⟨Z971,(R Z5029 u109 109),Z971,Z971⟩,⟨Z2070,(R Z5653 u100 100),Z2070,Z2070⟩,⟨(R u121 Z2960 121),Z6875,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4299,Z7724,Z4299,Z4299⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4779 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1234 u72 72),(R Z5260 u109 109),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5776,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3441,Z7077,Z3441,Z3441⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1675 1),(R Z5392 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z6056,Z2613,Z2613⟩,⟨Z3649,Z7326,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z853 65),Z4936,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u39 39),(R Z5489 u91 91),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2825,Z6786,Z2825,Z2825⟩,⟨Z3866,Z7581,Z3866,Z3866⟩⟩,⟨⟨(R u116 Z1012 116),Z5063,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2160 u58 58),(R (R Z5680 u100 100) u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3031 57),Z6898,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4515,Z7829,Z4515,Z4515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4734 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z5129 u100 100),Z1079,Z1079⟩,⟨Z2223,Z5713,Z2223,Z2223⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6940,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z4800 u12 12) u76 76) u91 91),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u28 Z1343 28),Z5295,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u103 Z2435 103),Z5802,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3506,Z7152,Z3506,Z3506⟩⟩,⟨⟨Z652,(R (R Z4866 u12 12) u76 76),Z652,Z652⟩,⟨Z1735,(R Z5433 u91 91),Z1735,Z1735⟩,⟨(R u116 Z2693 116),Z6472,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3733,Z7405,Z3733,Z3733⟩⟩,⟨⟨Z901,Z4981,Z901,Z901⟩,⟨(R Z1971 u110 110),(R Z5561 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6817,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4027 u12 12) u76 76),Z7627,(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4750 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),Z5156,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2245,Z5736,Z2245,Z2245⟩,⟨Z3327,Z6986,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4816 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1416 28),Z5345,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2507,(R Z5828 u109 109),Z2507,Z2507⟩,⟨Z3563,Z7219,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1779,(R Z5454 u91 91),Z1779,Z1779⟩,⟨Z2735,Z6727,Z2735,Z2735⟩,⟨Z3789,Z7489,Z3789,Z3789⟩⟩,⟨⟨Z935,Z5007,Z935,Z935⟩,⟨Z2030,(R Z5617 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6859,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4191,Z7705,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4766 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1203,(R Z5212 u91 91),Z1203,Z1203⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5763 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3385,Z7031,Z3385,Z3385⟩⟩,⟨⟨Z473,(R (R Z4832 u12 12) u76 76),Z473,Z473⟩,⟨(R u95 (R (R (R Z1604 u79 79) u87 87) u91 91) 95),Z5377,(R u95 (R (R (R Z1604 u79 79) u87 87) u91 91) 95),(R u95 (R (R (R Z1604 u79 79) u87 87) u91 91) 95)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5846,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3613,Z7274,Z3613,Z3613⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z4898 u12 12) u76 76),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1829,(R Z5476 u91 91),Z1829,Z1829⟩,⟨Z2771,Z6759,Z2771,Z2771⟩,⟨Z3833,Z7542,Z3833,Z3833⟩⟩,⟨⟨Z976,(R Z5033 u109 109),Z976,Z976⟩,⟨(R u57 Z2089 57),(R Z5663 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6884,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4319 u91 91),Z7800,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨Z270,(R (R (R Z4784 u12 12) u76 76) u91 91),Z270,Z270⟩,⟨(R u57 Z1248 57),Z5270,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5782,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3449,Z7091,Z3449,Z3449⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),(R (R (R Z4848 u12 12) u76 76) u100 100),(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91)⟩,⟨(R u65 Z1695 65),(R Z5396 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z6210,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3658,Z7337,Z3658,Z3658⟩⟩,⟨⟨Z864,(R Z4944 u109 109),Z864,Z864⟩,⟨(R u103 Z1909 103),(R Z5493 u91 91),(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨Z2832,Z6794,Z2832,Z2832⟩,⟨Z3881,Z7585,Z3881,Z3881⟩⟩,⟨⟨Z1025,(R Z5080 u109 109),Z1025,Z1025⟩,⟨Z2177,(R (R Z5684 u100 100) u109 109),Z2177,Z2177⟩,⟨(R u121 Z3045 121),Z6910,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28735 ok28735)
