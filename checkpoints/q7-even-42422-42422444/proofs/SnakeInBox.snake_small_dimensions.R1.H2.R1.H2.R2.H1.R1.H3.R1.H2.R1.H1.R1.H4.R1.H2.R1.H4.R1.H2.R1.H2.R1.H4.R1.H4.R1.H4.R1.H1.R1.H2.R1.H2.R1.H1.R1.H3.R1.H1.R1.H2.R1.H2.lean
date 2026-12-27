import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s35015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 90117) (lf 90117)) (node (lf 2214830105) (lf 8412697165899917639704) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1144014369366933558) (lf 1613893) (lf 1613893)) (node (lf 1603345245797105732) (lf 7010483400919983849484) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 352267) (lf 774704907143184412) (lf 352267) (lf 352267)) (node (lf 8486322021408760414342) (lf 1053928082765594652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 128657491050586) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772475567) (lf 8560009910810986151962) (lf 15772475567) (lf 15772475567))) (node (node (lf 14027202705) (lf 14228217940) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 8412553061706957799468) (lf 11745452199) (lf 11745452199)) (node (lf 118761551708356) (lf 8486529212276024311894) (lf 118761551708356) (lf 118761551708356)) (lf 1144050110474928310)) (node (node (lf 88520954912905) (lf 8264898033328603856920) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120606761) (lf 8265096207105371308084) (lf 8120606761) (lf 8120606761)) (node (lf 69825364418639) (lf 972886379418288198) (lf 69825364418639) (lf 69825364418639)) (lf 3162407))) (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 1053925883742339096) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276964839556) (lf 954865383637680186) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007335) (lf 972858889278242836) (lf 15504007335) (lf 15504007335))) (node (node (lf 112711552966797) (lf 1035920282600914984) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637749927) (lf 9371756729744811786280) (lf 15637749927) (lf 15637749927)) (node (lf 1712335) (lf 131956831289446) (lf 1712335) (lf 1712335)) (node (lf 1657386792259289136) (lf 7453250305681208459296) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 46731190542357) (lf 17046790270) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 8855401020266358947884) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631495) (lf 8486529214475047567450) (lf 122609976631495) (lf 122609976631495)) (lf 17114783935)) (node (node (lf 87421711769747) (lf 8264952076524132401176) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550758555) (lf 981883682867068980) (lf 12550758555) (lf 12550758555)) (node (lf 122610245099679) (lf 5903624711100845686792) (lf 122610245099679) (lf 122610245099679)) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 15369347235) (lf 8043591149838238384156) (lf 15369347235) (lf 15369347235)) (node (lf 50033081294923) (lf 9371999934020294885434) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500738601) (lf 7969759133148945661972) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433745) (lf 819754097556504628) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 11275272232) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556881) (lf 1053954471044661324) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 7453340383171314171946) (lf 811091) (lf 811091))) (node (node (lf 117110136283269) (lf 1080981567642140758) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 7822239241346715402292) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 1144037459111116896) (lf 53332287332377) (lf 53332287332377)) (lf 3293449)) (node (node (lf 18143888236557) (lf 837753101628162072) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 8264979114614571089974) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315872) (lf 8560036922513145774088) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178821))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 10469965852) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634004080183119200394) (lf 126458065109076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772442827) (lf 1044923081459761174) (lf 15772442827) (lf 15772442827))) (node (node (lf 5435957261) (lf 12214951990) (lf 5435957261) (lf 5435957261)) (node (lf 1417387) (lf 8634085125178692206632) (lf 1417387) (lf 1417387)) (node (lf 14698602707) (lf 1026937271326900308) (lf 14698602707) (lf 14698602707)) (node (lf 8523817079) (lf 7969930296323065118788) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768341) (lf 126453166309478) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 112162266251316) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 855760902866583564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227927)) (node (node (lf 2214846487) (lf 8043735262827291246616) (lf 2214846487) (lf 2214846487)) (node (lf 4228259873) (lf 918834387595395126) (lf 4228259873) (lf 4228259873)) (node (lf 6913024067) (lf 7305577262904345001996) (lf 6913024067) (lf 6913024067)) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 6509830169) (lf 8412724187497681911832) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289283) (lf 119859250413626) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638241477) (lf 8560036924712169029644) (lf 15638241477) (lf 15638241477))) (node (node (lf 1400971) (lf 954848892238331932) (lf 1400971) (lf 1400971)) (node (lf 26940786663433) (lf 94569274638376) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713499443340) (lf 125359358771296) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114652847) (lf 7969786158045244817434) (lf 17114652847) (lf 17114652847))) (node (node (lf 1812111379) (lf 15033524320) (lf 1812111379) (lf 1812111379)) (node (lf 1433767) (lf 119858310889516) (lf 1433767) (lf 1433767)) (node (lf 118761551593620) (lf 8855473100950141190230) (lf 118761551593620) (lf 118761551593620)) (lf 13872496543863466164312)) (node (node (lf 87971199090824) (lf 9371702677753190219800) (lf 87971199090824) (lf 87971199090824)) (node (lf 991257) (lf 954862085102796852) (lf 991257) (lf 991257)) (node (lf 105785658228184424395685918) (lf 999917872787210328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 6641584557038233780252) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 8412697184591615311930) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 7010456383720266088468) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 92367030124555) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879653513) (lf 8412553059507934543912) (lf 11879653513) (lf 11879653513)) (node (lf 14966972615) (lf 15704457322) (lf 14966972615) (lf 14966972615)) (node (lf 132506789224625) (lf 7969849211738563002400) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801122309) (lf 1080976069815566412) (lf 46732801122309) (lf 46732801122309)) (node (lf 1080961229026328744) (lf 8486484153190006341676) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568621101266) (lf 8855473103149164445786) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3187075)) (node (node (lf 120409073885339) (lf 810731503863889944) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532085) (lf 9371954894725486215220) (lf 1532085) (lf 1532085)) (node (lf 9371954918371161194702) (lf 8559955857719852957704) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 12148088965) (lf 810733702887145500) (lf 12148088965) (lf 12148088965)) (node (lf 99740291179273090748661770) (lf 117661435084876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608659625) (lf 7969849205141493235732) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1695883) (lf 954862086377865268) (lf 1695883) (lf 1695883)) (node (lf 8633859947400709554314) (lf 8265096200508301541416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1008921229322190992) (lf 8634040113371674230868) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 8560262121186212380714) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 1053962168901124186) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 8412535051706494795828) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509781) (lf 1053967665184194660) (lf 123709622509781) (lf 123709622509781)) (lf 3260685)) (node (node (lf 1279039888305635340) (lf 117657945423896) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866551) (lf 112162400469046) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025179297) (lf 8191237149027105013768) (lf 123710025179297) (lf 123710025179297)) (lf 3260743))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 8412670146501176623132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 139652204838996) (lf 1679437) (lf 1679437)) (node (lf 129207784521898) (lf 1044931877552914454) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288604689) (lf 100064887242806) (lf 3288604689) (lf 3288604689)) (node (lf 1417357) (lf 1026913082071089192) (lf 1417357) (lf 1417357)) (node (lf 14698569875) (lf 9371981933915436531796) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 8560262138778398425162) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768329) (lf 1144042957541720170) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161190) (lf 123157382692916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066907) (lf 1044916485665652756) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 6375596059) (lf 8855392002071987912728) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 963870383869182006) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 8191020978444014092300) (lf 15369789635) (lf 15369789635)) (lf 3539285)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 123705863954585) (lf 9371954879332323426328) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289221) (lf 128655343566906) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 7969786150348663422988) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 85771236081692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112241161) (lf 6862999535715749363752) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465223) (lf 15033368672) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262452601006) (lf 8560172040397571784730) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (node (lf 3288703017) (lf 131952938975276) (lf 3288703017) (lf 3288703017)) (node (lf 48934106488855) (lf 1053959968602800214) (lf 48934106488855) (lf 48934106488855)) (lf 1007675)) (node (node (lf 118757994471560) (lf 8264916047727113371672) (lf 118757994471560) (lf 118757994471560)) (node (lf 32439015923739) (lf 8486466143189543338036) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 5903588682303826657288) (lf 123710025195679) (lf 123710025195679)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8412471988117571960860) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 9371927876426256826426) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 6272613642368306118676) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 253963) (lf 954857688331354156) (lf 253963) (lf 253963)) (node (lf 1044931881915957384) (lf 116559507521576) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192781) (lf 954875279242330188) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 7969903254934091546656) (lf 958515) (lf 958515))) (node (node (lf 117108257235091) (lf 981901276328181844) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080961228892078224) (lf 8855473077860397006892) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 9371999951612480929882) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 120409073868947) (lf 8855256894083166552088) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482909) (lf 1035926878395613236) (lf 1482909) (lf 1482909)) (node (lf 9371954918370892693662) (lf 5903651732698609958920) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244351))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 15369347205) (lf 7822257242551085383708) (lf 15369347205) (lf 15369347205)) (node (lf 129206509478091) (lf 126457528238156) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080992019110461608) (lf 7674755343157132083220) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1433759) (lf 1026919680147488820) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 8265105207707556298792) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 981901275053113428) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7969903263730184568880) (lf 1859763) (lf 1859763))) (node (node (lf 47830836387863) (lf 1144034161448697946) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187605) (lf 9371765743541136310324) (lf 3557187605) (lf 3557187605)) (node (lf 123159866687700) (lf 1144040757646000230) (lf 123159866687700) (lf 123159866687700)) (lf 3244303)) (node (node (lf 88521223397517) (lf 126454038577176) (lf 88521223397517) (lf 88521223397517)) (node (lf 860289795624386718) (lf 123157516910646) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709958062240) (lf 666609712141336588) (lf 123709958062240) (lf 123709958062240)) (lf 3195211))) (node (node (node (lf 92919001391241) (lf 756688309341978648) (lf 92919001391241) (lf 92919001391241)) (node (lf 100617059377319) (lf 963856090218020892) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 126458199326806) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175161519) (lf 1044942872669356054) (lf 16175161519) (lf 16175161519))) (node (node (lf 10805715085) (lf 981886982677020730) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 1053934679835361320) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 8486484176279750525014) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 8560289168072744091736) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 6862891440528599253016) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161190) (lf 131953475846196) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122060489179290) (lf 999892583617118250) (lf 122060489179290) (lf 122060489179290)) (lf 3375389)) (node (node (lf 10805829787) (lf 8265105198911463276568) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 9371927874227233570870) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 9371972893730832941080) (lf 123705863905425) (lf 123705863905425)) (node (lf 954875284410613892) (lf 918836586618650682) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257863) (lf 8191327223218675843084) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 837761898996252712) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046766601) (lf 8264952085320225423400) (lf 7046766601) (lf 7046766601)) (node (lf 6375989319) (lf 131956697071716) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 8560262112390119358490) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 983047) (lf 1220629) (lf 1220629)) (node (lf 7583703081) (lf 8486457131592242069548) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748167) (lf 8634085152666482901082) (lf 119311441748167) (lf 119311441748167)) (lf 1720444884832141374)) (node (node (lf 50031738724379) (lf 98966247473176) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 8265123228703135580212) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 7674476113383164837896) (lf 140202833862863) (lf 140202833862863)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 6715425576528734748700) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575395639430) (lf 1026922977675739194) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243881) (lf 8560009907512451268628) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81605370723245044590002182) (lf 1080958477629521964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 125355600674856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573325) (lf 1008918474770874444) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 7453340380972290916390) (lf 974899) (lf 974899))) (node (node (lf 117108525703317) (lf 116557293224020) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 1144008871808794668) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 1026943868396666976) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 8043618171440365453450) (lf 7822257240352062128152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341815) (lf 1144013269855305780) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 6493974564656153624584) (lf 53332690018337) (lf 53332690018337)) (lf 3408193))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 1026919682362589316) (lf 123155772080156) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 120410416439491) (lf 117661971955796) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 8560262109091584475156) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 1144013270459334708) (lf 1187857) (lf 1187857)) (node (lf 164929764409356) (lf 9371909852132142661672) (lf 164929764409356) (lf 164929764409356)) (node (lf 14430150867) (lf 1008922872817385556) (lf 14430150867) (lf 14430150867)) (node (lf 958565) (lf 7969903271426765963326) (lf 958565) (lf 958565))) (node (node (lf 84023517546404981246148614) (lf 123154631426144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 8264979113515059462196) (lf 1499191) (lf 1499191)) (node (lf 123159866671256) (lf 666609718919331852) (lf 123159866671256) (lf 123159866671256)) (lf 3195157)) (node (node (lf 10805813389) (lf 139648178307096) (lf 10805813389) (lf 10805813389)) (node (lf 1144019320927797406) (lf 131953610063926) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859683) (lf 6272559594774731063308) (lf 1859683) (lf 1859683)) (lf 3178833))) (node (node (node (lf 756688309476966532) (lf 954846693215076376) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 127005875298467) (lf 8855464061865049227292) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920055308) (lf 139652339056726) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17114734799) (lf 6493974574551758274586) (lf 17114734799) (lf 17114734799))) (node (node (lf 11879456905) (lf 1053944576715079738) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 810742498980167724) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486509076) (lf 8412724221582542372950) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17114783927)) (node (node (lf 1677893641) (lf 9371648634557661675544) (lf 1677893641) (lf 1677893641)) (node (lf 991287) (lf 8855355988668131672116) (lf 991287) (lf 991287)) (node (lf 53332690034775) (lf 972881981371777086) (lf 53332690034775) (lf 53332690034775)) (lf 3490077)) (node (node (lf 14966579355) (lf 8855401009271242670104) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 8855473083357955145782) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 7969687071156861091852) (lf 1876069) (lf 1876069)) (lf 3473755))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 8855419023669752184856) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128323) (lf 112162668904506) (lf 46734412128323) (lf 46734412128323)) (node (lf 1603345245998456900) (lf 7969714092754625363980) (lf 1603345245998456900) (lf 1603345245998456900))) (node (node (lf 614411) (lf 810733704162213916) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 9371999917527620468764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260804) (lf 131956025983066) (lf 114362968260804) (lf 114362968260804)) (node (lf 17114685647) (lf 7969741122048971030554) (lf 17114685647) (lf 17114685647))) (node (node (lf 7674638256168252833928) (lf 14362435670) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 837764096744439852) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708308) (lf 8855464093750886432854) (lf 118761551708308) (lf 118761551708308)) (lf 66528440295513)) (node (node (lf 119307817394325) (lf 8412471985918548705304) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120606745) (lf 8412670159695316156468) (lf 8120606745) (lf 8120606745)) (node (lf 69825364418591) (lf 972888578441543754) (lf 69825364418591) (lf 69825364418591)) (lf 3211559))) (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 1008894837687255184) (lf 9371999915328597213208) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1630279) (lf 8265105217603160948794) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1044916484389912596) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 1053934681110429736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318121824393) (lf 100066832859176) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893198023) (lf 15436021862) (lf 13893198023) (lf 13893198023)) (node (lf 16175145169) (lf 7969786161343779700768) (lf 16175145169) (lf 16175145169))) (node (node (lf 46732801155093) (lf 981896878281670732) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833297) (lf 963864886311043116) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 8634103167064992415834) (lf 135804653068487) (lf 135804653068487)) (lf 17114587327)) (node (node (lf 120407194837147) (lf 8412526029114077249560) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 9371927873127721943092) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612367) (lf 6124985639985762959368) (lf 140202699612367) (lf 140202699612367)) (lf 3522869))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (node (lf 15369412771) (lf 8264952078723155656732) (lf 15369412771) (lf 15369412771)) (node (lf 58829979623499) (lf 1080966173204283450) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642281) (lf 8560054943508725055508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695889) (lf 837768496066019380) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 139649252048936) (lf 129205167055019) (lf 129205167055019)) (node (lf 132505178579089) (lf 1144026463994839116) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 8560145027595900534826) (lf 811059) (lf 811059))) (node (node (lf 6641530511650192507012) (lf 117657073287254) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550856883) (lf 7896026217641687826484) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 8855473108646722584676) (lf 66526426865689) (lf 66526426865689)) (lf 3326217)) (node (node (lf 15944730714125) (lf 9371783742546483036184) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 8412553067204515938358) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457250336) (lf 8191147077034557440008) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162439))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540203047) (lf 139648446742556) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478226456714) (lf 128657088397396) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772442795) (lf 909818389160312854) (lf 15772442795) (lf 15772442795))) (node (node (lf 2214731785) (lf 1080963975187660854) (lf 2214731785) (lf 2214731785)) (node (lf 11611234445) (lf 1008898683561574440) (lf 11611234445) (lf 11611234445)) (node (lf 14430134467) (lf 9371972926716181774420) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 8560226106682844512324) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 1144040758518464614) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841255) (lf 116560312827956) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844702937114) (lf 972854493581082636) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3277079)) (node (node (lf 6375612447) (lf 8412670144302153367576) (lf 6375612447) (lf 6375612447)) (node (lf 401441) (lf 954863184614424630) (lf 401441) (lf 401441)) (node (lf 6913024035) (lf 7453151215494289850380) (lf 6913024035) (lf 6913024035)) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 8486511163792654336024) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311491) (lf 123157785346106) (lf 125907840311491) (lf 125907840311491)) (node (lf 127558718603460) (lf 6494019602851450667020) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1663115) (lf 981870490002604060) (lf 1663115) (lf 1663115)) (node (lf 57727649128487) (lf 8412490009113151242280) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362968211596) (lf 126458870415456) (lf 114362968211596) (lf 114362968211596)) (node (lf 1144046262452797646) (lf 8560081968405024210970) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 1812127763) (lf 15301640199) (lf 1812127763) (lf 1812127763)) (node (lf 1564847) (lf 125355869110316) (lf 1564847) (lf 1564847)) (node (lf 1761367) (lf 1035945570093285462) (lf 1761367) (lf 1761367)) (lf 1040507)) (node (node (lf 972865490711117960) (lf 94568200896536) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8120508441) (lf 9371900851529957670964) (lf 8120508441) (lf 8120508441)) (node (lf 123710025195735) (lf 1044953869060997208) (lf 123710025195735) (lf 123710025195735)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 6862945485923151052828) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 8486484160886587736122) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805189808295) (lf 7969687075554907602964) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 1144006673658003496) (lf 253969) (lf 253969)) (node (lf 15637815465) (lf 837761897721184296) (lf 15637815465) (lf 15637815465)) (node (lf 1695943) (lf 139653681234026) (lf 1695943) (lf 1695943)) (node (lf 132506722107568) (lf 8191210140623480274976) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 83417800140907063963435012) (lf 112159515148364) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8855234388183685070992) (lf 981879284820557868) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108004270019068102) (lf 1035947769116541018) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195139)) (node (node (lf 102815008776339) (lf 9371756720948718764056) (lf 102815008776339) (lf 102815008776339)) (node (lf 1532077) (lf 8486529193584326639668) (lf 1532077) (lf 1532077)) (node (lf 8265145767599913156766) (lf 720650709317632008) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 15369412777) (lf 9371756723147742019612) (lf 15369412777) (lf 15369412777)) (node (lf 99740291233317385788735498) (lf 119860458373196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404841) (lf 8560145015501272629268) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1302663) (lf 963869285632622644) (lf 1302663) (lf 1302663)) (node (lf 8633913991695816810634) (lf 8412670153098246389800) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1080978823360118928) (lf 8855401042256591503444) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023635) (lf 7969849220534656024624) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957683957892) (lf 1080983766396960858) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 8486322028001467220020) (lf 12550824083) (lf 12550824083)) (node (lf 119311441764505) (lf 1080989262948466788) (lf 119311441764505) (lf 119311441764505)) (lf 3293453)) (node (node (lf 1279038238836817932) (lf 119856968712216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 116560447045686) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025113761) (lf 7674755336560062316552) (lf 123710025113761) (lf 123710025113761)) (lf 3293511))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811120685952419553286) (lf 954848890963263516) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 119861129461846) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175161575) (lf 909831583300042774) (lf 16175161575) (lf 16175161575))) (node (node (lf 5436088337) (lf 12483387450) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 9371972902526925963304) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 1053958869091172436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800663) (lf 8191327260602071187536) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 139647305891960) (lf 2214797335) (lf 2214797335)) (node (lf 135252682399922) (lf 125356405981236) (lf 135252682399922) (lf 135252682399922)) (node (lf 122610245001371) (lf 118755510910998) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 4228112407) (lf 954846691940007960) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 8486484158687564480566) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 8559955859918876213260) (lf 15369789603) (lf 15369789603)) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 88521223381137) (lf 8486529178191163850776) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311429) (lf 131953878499386) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400238713586335814) (lf 8560081960708442816524) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 81000833945388945089052676) (lf 1144000076588236828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670217) (lf 98967321215016) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 139653010145376) (lf 6376005711) (lf 6376005711)) (node (lf 1144046262184165550) (lf 7969903251635556663322) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 12013756563) (lf 15436177510) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 11543707692) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 1080981566367072342) (lf 52232641372183) (lf 52232641372183)) (lf 25502367860)) (node (node (lf 972865490711117960) (lf 774702706844860440) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11585104751532957909034) (lf 8855401024664405458996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025162959) (lf 6124949611188743929864) (lf 123710025162959) (lf 123710025162959)) (lf 3260715))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 756690507358601244) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1008908579166224442) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 6493974571253223391252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385055) (lf 981879286095626284) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 117659019165736) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 8855401037858544992332) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007735) (lf 8191327234213792120864) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670547) (lf 1008922874092453972) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 1035922480349102124) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1080983765390327898) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 6862900449933387776138) (lf 819738703118647320) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1417373) (lf 1053941276905127988) (lf 1417373) (lf 1417373)) (node (lf 9371950412022486253726) (lf 6493947543058389352456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309887))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 15369412741) (lf 837755300651417628) (lf 15369412741) (lf 15369412741)) (node (lf 120410282221763) (lf 128656551526476) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108541542568) (lf 7969903248337021779988) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1695903) (lf 1053941277911760948) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 8412679160297501147176) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 8412724220483030745172) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8191327243009885143088) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 1026943869671735392) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387172460461703188) (lf 102266661453876) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008925627905638552) (lf 1080992561483350122) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260687)) (node (node (lf 10805813403) (lf 128653061865496) (lf 10805813403) (lf 10805813403)) (node (lf 1144019321196298414) (lf 125356540198966) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709957996704) (lf 5682263784414951669772) (lf 123709957996704) (lf 123709957996704)) (lf 3342667))) (node (node (node (lf 6198790635083801870468) (lf 810731505138958360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 1008892086491807772) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495239061920104516) (lf 128657222615126) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114734823) (lf 999917870841004054) (lf 17114734823) (lf 17114734823))) (node (node (lf 11879456909) (lf 1008908580441292858) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 1080956277599633448) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 8855419057754612645974) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986667575)) (node (node (lf 5972893719) (lf 85772107743256) (lf 5972893719) (lf 5972893719)) (node (lf 450613) (lf 12080578612) (lf 450613) (lf 450613)) (node (lf 120410617757850) (lf 936845487368699952) (lf 120410617757850) (lf 120410617757850)) (lf 3391773)) (node (node (lf 12819112095) (lf 8412679151501408124952) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1008906380142968886) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 6272586616372495335436) (lf 15772442819) (lf 15772442819)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 725166411895472272) (lf 8634112137980363456536) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1026932878448541828) (lf 7896161328929044070458) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 8560262104693537964044) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 11275427880) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940892388331929608) (lf 8412526037910170271784) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14027448523) (lf 15301804132) (lf 14027448523) (lf 14027448523)) (node (lf 202317723664464) (lf 6494001599448057430048) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 46731190509587) (lf 1106040) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318524526761) (lf 954857687056285740) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881991) (lf 8855446081551400173658) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544902398014)) (node (node (lf 85231410240267290920763402) (lf 7527082313574408159256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325099) (lf 8412697181293080428596) (lf 12819325099) (lf 12819325099)) (node (lf 140202833862815) (lf 8559919828922833928200) (lf 140202833862815) (lf 140202833862815)) (lf 3522861))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 11611218083) (lf 6862999529118679597084) (lf 11611218083) (lf 11611218083)) (node (lf 1035945575865442438) (lf 9371972912422530613306) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500754985) (lf 6494001592850987663380) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187979) (lf 94567329103916) (lf 1187979) (lf 1187979)) (node (lf 90068884532267570048622602) (lf 126455112319016) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132505178595533) (lf 1026932873280389196) (lf 132505178595533) (lf 132505178595533)) (node (lf 1007715) (lf 8560145025396877279270) (lf 1007715) (lf 1007715))) (node (node (lf 99516071190661) (lf 116557561659476) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959840803) (lf 6863008549512073887796) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348761) (lf 1035951067651424352) (lf 53332287348761) (lf 53332287348761)) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 7896044216647034552344) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 102266795671606) (lf 4228341791) (lf 4228341791)) (node (lf 53332689952801) (lf 8560009900915381501960) (lf 53332689952801) (lf 53332689952801)) (lf 3473729))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 1026919682631024772) (lf 125354795368476) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 129207314800843) (lf 119860995244116) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630370142498865226) (lf 792718200033984534) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 1140957193) (lf 1144013269854748683) (lf 1140957193) (lf 1140957193)) (node (lf 164929965760524) (lf 981877085797302312) (lf 164929965760524) (lf 164929965760524)) (node (lf 14698586323) (lf 9371954912317672259668) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 8191327250706466537534) (lf 958549) (lf 958549))) (node (node (lf 84023517546408279848181766) (lf 125353386246244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309031) (lf 8633913994989921583156) (lf 4228309031) (lf 4228309031)) (node (lf 1794139) (lf 720652914045222924) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 720662262378037388) (lf 7896125281440327368728) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9371806279240076607646) (lf 12214796342) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6913040483) (lf 6493920523659648335884) (lf 6913040483) (lf 6913040483)) (lf 3211601))) (node (node (node (lf 756688309946753158) (lf 1026904287253135384) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 127005875364007) (lf 1026906485001322524) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 123159932829786) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734767) (lf 7010483408616565243930) (lf 17114734767) (lf 17114734767))) (node (node (lf 14026940553) (lf 102263910498362) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 8486511197877514797142) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975)) (node (node (lf 5972893717) (lf 6862945483724127797272) (lf 5972893717) (lf 5972893717)) (node (lf 434217) (lf 918833288083767348) (lf 434217) (lf 434217)) (node (lf 69825498701915) (lf 999903578733396030) (lf 69825498701915) (lf 69825498701915)) (lf 3522845)) (node (node (lf 14966841503) (lf 963853891194765336) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1035927977907241014) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 6125039685380314759180) (lf 57731139264581) (lf 57731139264581)) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (node (lf 2214830097) (lf 981868289704280088) (lf 2214830097) (lf 2214830097)) (node (lf 55531042086981) (lf 116560715481146) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241507) (lf 6494001588452941152268) (lf 15638241507) (lf 15638241507))) (node (node (lf 1155211) (lf 837755301926486044) (lf 1155211) (lf 1155211)) (node (lf 1384489) (lf 1080949680529866780) (lf 1384489) (lf 1384489)) (node (lf 936861435992506508) (lf 14630715482) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114685615) (lf 6494019610548032061466) (lf 17114685615) (lf 17114685615))) (node (node (lf 1204243) (lf 14630838362) (lf 1204243) (lf 1204243)) (node (lf 1433771) (lf 112161729380396) (lf 1433771) (lf 1433771)) (node (lf 972894631594852500) (lf 1026938370838528086) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121147497)) (node (node (lf 119307280490633) (lf 8486258962213521129496) (lf 119307280490633) (lf 119307280490633)) (node (lf 335897) (lf 8486457135990288580660) (lf 335897) (lf 335897)) (node (lf 105784551419033653416149022) (lf 972891876976427088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227943))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 1080947481506611224) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 8855401027962940342330) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781959) (lf 5903651739295679725588) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 1080956278874701864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128104984289447) (lf 819747499211669544) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972619) (lf 139653412798566) (lf 14966972619) (lf 14966972619)) (node (lf 16175145137) (lf 8191147090228696973344) (lf 16175145137) (lf 16175145137))) (node (node (lf 46731190509573) (lf 1008918476045942860) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030800529) (lf 9371909854331165917228) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002144061571270) (lf 1026940569861783642) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204243140798)) (node (node (lf 102814874558611) (lf 8486313005409049673752) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 8412724202890844700724) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612319) (lf 6493920521460625080328) (lf 140202699612319) (lf 140202699612319)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 11611218053) (lf 8412526031313100505116) (lf 11611218053) (lf 11611218053)) (node (lf 58829979639883) (lf 1144016568390189114) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044840) (lf 7969786154746709934100) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1302667) (lf 12080701492) (lf 1302667) (lf 1302667)) (node (lf 129205167022243) (lf 918826691014000680) (lf 129205167022243) (lf 129205167022243)) (node (lf 132506252353681) (lf 8412679184486756958292) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 8560172049193664806954) (lf 679987) (lf 679987))) (node (node (lf 7822122132367603810436) (lf 1008926172627337306) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388643) (lf 8043600170231632674868) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 1035953266674679908) (lf 66526963769369) (lf 66526963769369)) (lf 3178765)) (node (node (lf 18143888187405) (lf 112160387203096) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 8486340043499488362550) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401054597152) (lf 8560081958509419560968) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211591))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 918820093944234012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058123378647646346) (lf 131955623329876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 972870983906312214) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288473609) (lf 1080963975456096310) (lf 3288473609) (lf 3288473609)) (node (lf 1450157) (lf 8486529186987256873000) (lf 1450157) (lf 1450157)) (node (lf 14430134419) (lf 8855473099850629562452) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 8560262135479863541828) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 128651921129578) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322663) (lf 117659824472116) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696388194831515674) (lf 1044912087619141644) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293463)) (node (node (lf 2080595991) (lf 8486457120597125791768) (lf 2080595991) (lf 2080595991)) (node (lf 175926021586976) (lf 8486466144289054965814) (lf 175926021586976) (lf 175926021586976)) (node (lf 15504023779) (lf 7674512144379207122956) (lf 15504023779) (lf 15504023779)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 88521357631641) (lf 8855446045267516456984) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182403) (lf 125356808634426) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7010528436916257636364) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 1053928084040663068) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 774711502937882664) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 128657893703776) (lf 1695823) (lf 1695823)) (node (lf 1144046262452797614) (lf 7969849208440028119066) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 10403094675) (lf 15301640203) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 9371981935014948159574) (lf 52232775721031) (lf 52232775721031)) (lf 1007723)) (node (node (lf 118757994471572) (lf 7822194189957278826520) (lf 118757994471572) (lf 118757994471572)) (node (lf 1531963) (lf 8043744285419708792884) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 5460866824533992112136) (lf 123710025195727) (lf 123710025195727)) (lf 3408169))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 92369446043676) (lf 1466531) (lf 1466531)) (node (lf 12027736550504854511622) (lf 8634058113476532584506) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076843046387410583718) (lf 8559982885914686996500) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385041) (lf 837764098019508268) (lf 385041) (lf 385041)) (node (lf 15637749897) (lf 9371783751342576058408) (lf 15637749897) (lf 15637749897)) (node (lf 1827023) (lf 16107110512) (lf 1827023) (lf 1827023)) (node (lf 974965) (lf 8560145022098342395936) (lf 974965) (lf 974965))) (node (node (lf 86321931657363) (lf 1144026464867303500) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080961229026328720) (lf 1008900882584829996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108007568621101254) (lf 9371981937213971415130) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3227907)) (node (node (lf 120407194820755) (lf 6863008534118911098904) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532061) (lf 1026919679140855860) (lf 1532061) (lf 1532061)) (node (lf 9371954918371161194654) (lf 972852292208476168) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3506491))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 15369314437) (lf 819740902141902876) (lf 15369314437) (lf 15369314437)) (node (lf 113813212455107) (lf 123158993305676) (lf 113813212455107) (lf 113813212455107)) (node (lf 132506789388457) (lf 7969876226739257507860) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1433735) (lf 981883684142137396) (lf 1433735) (lf 1433735)) (node (lf 8633913990596238000266) (lf 954855488033030184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670224) (lf 963886876543598676) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023603) (lf 8191210149419573297200) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957885309060) (lf 119856096542810) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6863008549520194945170) (lf 8633895980591412068404) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622509721) (lf 1144039658134372452) (lf 123709622509721) (lf 123709622509721)) (lf 3162383)) (node (node (lf 1279039888305586188) (lf 123155503644696) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551833775) (lf 117659958689846) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 8191327221019652587528) (lf 123709622460577) (lf 123709622460577)) (lf 3342663))) (node (node (node (lf 9740061028098951421958) (lf 1105931) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88859811120685952352403462) (lf 8043744272225569259548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 123159664394326) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114734827) (lf 972881979022753814) (lf 17114734827) (lf 17114734827))) (node (node (lf 5436219409) (lf 918836587893719098) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 8855473075661373751336) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1080980466855444564) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 8560262142076933308496) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233367) (lf 6198808653873847435288) (lf 48930482233367) (lf 48930482233367)) (node (lf 135252212596902) (lf 126455917625396) (lf 135252212596902) (lf 135252212596902)) (node (lf 122060489244874) (lf 972862190162477082) (lf 122060489244874) (lf 122060489244874)) (lf 3277083)) (node (node (lf 6375596055) (lf 9371900836136794882072) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 8855419040162426601526) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 972854491231731724) (lf 15772475619) (lf 15772475619)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863938201) (lf 8855464059666025971736) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182341) (lf 12483231802) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400238713586335782) (lf 7969849200743446724620) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 81000834017446539126980612) (lf 774711504212951080) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046832169) (lf 7896017203845363302440) (lf 7046832169) (lf 7046832169)) (node (lf 5302214727) (lf 126459138850916) (lf 5302214727) (lf 5302214727)) (node (lf 1144042963649282222) (lf 7969930273233320935450) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 14161240211) (lf 15704612970) (lf 14161240211) (lf 14161240211)) (node (lf 3288702993) (lf 7896161321232462676012) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151174) (lf 1144031961552978006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2089087)) (node (node (lf 1269787) (lf 6715425574329711493144) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 963869284357554228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862871) (lf 6493884492663606050824) (lf 140202833862871) (lf 140202833862871)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8264916049926136627228) (lf 15235080355) (lf 15235080355)) (node (lf 963883583311200390) (lf 8486529196882861523002) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273498665) (lf 7010483405318030360596) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647199) (lf 1008900883859898412) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 119858042454056) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716465226540220432) (lf 963882478497087564) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974947) (lf 8560262115688654241824) (lf 974947) (lf 974947))) (node (node (lf 117110136283283) (lf 1026937272601968724) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 1053936878858616876) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 1144034160576233562) (lf 66526426882133) (lf 66526426882133)) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 9371765728147973521432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 102266662387868) (lf 9371999930721760002100) (lf 102266662387868) (lf 102266662387868)) (node (lf 1843297) (lf 7969687068957837836296) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 810742502202294404) (lf 112160655638556) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 129206375243971) (lf 131955086458956) (lf 129206375243971) (lf 129206375243971)) (node (lf 131957033582760) (lf 7969930269934786052116) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1695919) (lf 98965107179572) (lf 1695919) (lf 1695919)) (node (lf 164929965760554) (lf 8486466136592473571368) (lf 164929965760554) (lf 164929965760554)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 135255098540210) (lf 8560262124484747264048) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84022336846697872777953286) (lf 1035951068926492768) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170901) (lf 7822257255745224917044) (lf 12148170901) (lf 12148170901)) (node (lf 119311374647448) (lf 1144042956669255786) (lf 119311374647448) (lf 119311374647448)) (lf 3293455)) (node (node (lf 10537361557) (lf 131951596797976) (lf 10537361557) (lf 10537361557)) (node (lf 1144019321196298398) (lf 126456051843126) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1013431976446263456) (lf 5903624713299868942348) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457357))) (node (node (node (lf 684626317392527492) (lf 10201653272) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875314855) (lf 9371954881531346681884) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495239061920104460) (lf 131955757547606) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175128783) (lf 6125039693076896153626) (lf 16175128783) (lf 16175128783))) (node (node (lf 14026940557) (lf 1026922978950807610) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 1144006672785539112) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 981902374564741206) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17114783975)) (node (node (lf 18143619751945) (lf 8412417942723020161048) (lf 18143619751945) (lf 18143619751945)) (node (lf 450601) (lf 139650057355316) (lf 450601) (lf 450601)) (node (lf 999919527894007962) (lf 972874284387729456) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440925)) (node (node (lf 14966595743) (lf 8486466127796380549144) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 1026920778652483638) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 6493947545257412608012) (lf 15772442787) (lf 15772442787)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 1008894837821505688) (lf 1035911485232824344) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026937276495052932) (lf 8265096210403906191418) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608413863) (lf 8560289126291302236172) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 918826692289069096) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653543) (lf 8633886966795087544360) (lf 11879653543) (lf 11879653543)) (node (lf 14027448519) (lf 139653278580836) (lf 14027448519) (lf 14027448519)) (node (lf 202317723664432) (lf 7969741125347505913888) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 46732801122323) (lf 983051) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 9371900847131911159852) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653084887) (lf 1008926171352268890) (lf 135804653084887) (lf 135804653084887)) (lf 1720444884831944766)) (node (node (lf 85232590831888008332066826) (lf 7822230218754297856024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325083) (lf 8486484157588052852788) (lf 12819325083) (lf 12819325083)) (node (lf 122610245099727) (lf 666607513118081032) (lf 122610245099727) (lf 122610245099727)) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3506547) (lf 4630618117) (lf 4630618117)) (node (lf 12148088995) (lf 98966515908636) (lf 12148088995) (lf 12148088995)) (node (lf 8486466157489704943750) (lf 1035930176930496570) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 7969741118750436147220) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 1144008872681259052) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 128654135607336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353743) (lf 8855473095452583051340) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007699) (lf 8560262118987189125158) (lf 1007699) (lf 1007699))) (node (node (lf 117108257235077) (lf 1008923973604081750) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 1053965466160939104) (lf 66526426882073) (lf 66526426882073)) (lf 3227913)) (node (node (lf 1286173) (lf 8043618169236979400728) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 7822257256844736544822) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 6494001586253917896712) (lf 53332287299617) (lf 53332287299617)) (lf 3522881))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 126454307012636) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 123159530176596) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630370142498865194) (lf 972862187813158934) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 2214731789) (lf 1144013270727770164) (lf 2214731789) (lf 2214731789)) (node (lf 11879686315) (lf 9371927866530652176424) (lf 11879686315) (lf 11879686315)) (node (lf 14295916739) (lf 8486529211176512684116) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 8560262132181328658494) (lf 958517) (lf 958517))) (node (node (lf 84023517546408279781031942) (lf 125353654681700) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309015) (lf 837768494790950964) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 720652914447876108) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 1302559) (lf 8855355973274968883224) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 139650191573046) (lf 516145) (lf 516145)) (node (lf 7181475939) (lf 7010429357724455305228) (lf 7181475939) (lf 7181475939)) (lf 3244369))) (node (node (node (lf 106507) (lf 1080947482513244184) (lf 106507) (lf 106507)) (node (lf 6715398561535624495238) (lf 1035913684256079900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724082829) (lf 125358956118106) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114685671) (lf 7453205266386399789082) (lf 17114685671) (lf 17114685671))) (node (node (lf 11879587985) (lf 1144016569262653498) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 102266124582956) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1008923972329013334) (lf 117112149942421) (lf 117112149942421)) (lf 16577781943)) (node (node (lf 2214797321) (lf 92369177608216) (lf 2214797321) (lf 2214797321)) (node (lf 434201) (lf 9371864822732938641460) (lf 434201) (lf 434201)) (node (lf 69825498701911) (lf 936856482887630916) (lf 69825498701911) (lf 69825498701911)) (lf 3178785)) (node (node (lf 999903581619609754) (lf 9371909843336049639448) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15235375299) (lf 8855491097756464660534) (lf 15235375299) (lf 15235375299)) (node (lf 13134604255219359170628) (lf 6272613637970259607564) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3539291))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 6509830173) (lf 9371927857734559154200) (lf 6509830173) (lf 6509830173)) (node (lf 11953940561512599404548) (lf 117660227125306) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789637) (lf 7969741114352389636108) (lf 15369789637) (lf 15369789637))) (node (node (lf 1269899) (lf 10470121500) (lf 1269899) (lf 1269899)) (node (lf 3288670247) (lf 1144000075715772444) (lf 3288670247) (lf 3288670247)) (node (lf 114362968260748) (lf 139652607492186) (lf 114362968260748) (lf 114362968260748)) (node (lf 17114652879) (lf 7010528444612839030810) (lf 17114652879) (lf 17114652879))) (node (node (lf 1543675923) (lf 14630871130) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 116559775957036) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 9371972927815693402198) (lf 117112082825364) (lf 117112082825364)) (lf 8121032793)) (node (node (lf 119307817394313) (lf 756688308335345688) (lf 119307817394313) (lf 119307817394313)) (node (lf 991273) (lf 8634031088580233429044) (lf 991273) (lf 991273)) (node (lf 105785658228184424664186910) (lf 1044949471014486096) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3260711))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 1143997876692516888) (lf 2886000675) (lf 2886000675)) (node (lf 12027664488512300269574) (lf 963872582892437562) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 6125012668180596998164) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 92367030124551) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695947) (lf 131957099724906) (lf 1695947) (lf 1695947)) (node (lf 16174948529) (lf 8560081971703559094304) (lf 16174948529) (lf 16174948529))) (node (node (lf 46732801187861) (lf 1053954472319729740) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 8265123224305089069100) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 999917878962176198) (lf 8634112174264247173210) (lf 999917878962176198) (lf 999917878962176198)) (lf 3162371)) (node (node (lf 120407060603027) (lf 8633886957998994522136) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 1008905280631341108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202699579551) (lf 7969660047360073564168) (lf 140202699579551) (lf 140202699579551)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 15369347241) (lf 8633886960198017777692) (lf 15369347241) (lf 15369347241)) (node (lf 99739700883462732043010058) (lf 116561923440716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404901) (lf 8560081965106489327636) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1433739) (lf 12080734260) (lf 1433739) (lf 1433739)) (node (lf 6862972516324592599178) (lf 7896161319033439420456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080987069898670284) (lf 8486466160781729382484) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 111830139851395718072385586) (lf 8191327239711350259754) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309074) (lf 1035947770123173978) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 8264961099116549947444) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987498008) (lf 9371981942711529554020) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3244301)) (node (node (lf 1279039888305635348) (lf 116558433779736) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309471) (lf 837769594302578742) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179345) (lf 8560145008904202862600) (lf 123710025179345) (lf 123710025179345)) (lf 3227975))) (node (node (node (lf 9739988966106397196292) (lf 3473791) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 8043735265026314502172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 14228062292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 972874282441244694) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 100064618807350) (lf 5435957257) (lf 5435957257)) (node (lf 11879686285) (lf 8855464068462118993960) (lf 11879686285) (lf 11879686285)) (node (lf 14698569923) (lf 1035944470581657684) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 8560289157077627813956) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346069) (lf 128652189565034) (lf 48929945346069) (lf 48929945346069)) (node (lf 104465887019174) (lf 119858847760436) (lf 104465887019174) (lf 104465887019174)) (node (lf 122610245066955) (lf 972858891627593748) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)) (node (node (lf 4228112411) (lf 8634031073187070640152) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 8855401025763917086774) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 7969660049559096819724) (lf 15772459235) (lf 15772459235)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 1008889887468552216) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 126456320278586) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273482311) (lf 7453250294686092181516) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 42334217805837) (lf 1080949681536499740) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766631) (lf 6715425583125804515368) (lf 7046766631) (lf 7046766631)) (node (lf 5436465227) (lf 131956428636256) (lf 5436465227) (lf 5436465227)) (node (lf 1080992568866095278) (lf 8560145018799807512602) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 12013707411) (lf 15301959780) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 128654404042796) (lf 3288719405) (lf 3288719405)) (node (lf 52232775720983) (lf 8855491115348650704982) (lf 52232775720983) (lf 52232775720983)) (lf 1007707)) (node (node (lf 118757524668552) (lf 7895981166252251250712) (lf 118757524668552) (lf 118757524668552)) (node (lf 34638576050203) (lf 8412679166894570913844) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862875) (lf 5682227753418909384712) (lf 140202833862875) (lf 140202833862875)) (lf 3195179))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 1859747) (lf 8264898035527627112476) (lf 1859747) (lf 1859747)) (node (lf 98531217821735768159698950) (lf 981886981401952314) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 6125039689778361270292) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 11543863340) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 112161460944936) (lf 128104984289417) (lf 128104984289417)) (node (lf 1712209) (lf 17046683768) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 7969885240535582031904) (lf 958563) (lf 958563))) (node (node (lf 99516071190675) (lf 963886877818667092) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026295952) (lf 1026915281094344748) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108007568553951430) (lf 1053962167626055770) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3252619)) (node (node (lf 120409073901723) (lf 100065759117336) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482925) (lf 9371972909123995729972) (lf 1482925) (lf 1482925)) (node (lf 9371954918371161129118) (lf 1044909887320145928) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 15369412781) (lf 102265050841116) (lf 15369412781) (lf 15369412781)) (node (lf 120410416455883) (lf 125358016593996) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033582820) (lf 7969885233938512265236) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1695879) (lf 1008905281906409524) (lf 1695879) (lf 1695879)) (node (lf 8633913991695749628042) (lf 9371900844932887904296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898653840) (lf 9371909876321398472788) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1859795) (lf 8560145030894435418160) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 1144034161180262490) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 819754096281436212) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 1053968764695822438) (lf 123709622493337) (lf 123709622493337)) (lf 3211535)) (node (node (lf 88521223397525) (lf 125354526933016) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551833759) (lf 119858981978166) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958062288) (lf 8560262102494514708488) (lf 123709958062288) (lf 123709958062288)) (lf 3162443))) (node (node (node (lf 92919001325701) (lf 702645114081869848) (lf 92919001325701) (lf 92919001325701)) (node (lf 100616656707747) (lf 8855401011470265925660) (lf 100616656707747) (lf 100616656707747)) (node (lf 42336231399437) (lf 125358687682646) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175161551) (lf 1044939574134423574) (lf 16175161551) (lf 16175161551))) (node (node (lf 9731940489) (lf 954865384912748602) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 1035920281325846568) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 1144030862041350228) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 8560289163674697580624) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910025) (lf 6641530511643681980440) (lf 1677910025) (lf 1677910025)) (node (lf 135252682399910) (lf 128654940913716) (lf 135252682399910) (lf 135252682399910)) (node (lf 122060489244826) (lf 972868787232243750) (lf 122060489244826) (lf 122060489244826)) (lf 3293467)) (node (node (lf 6375858207) (lf 8043744270026546003992) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 981884782378696758) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 5903651734897633214476) (lf 15504007363) (lf 15504007363)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 1026904285978066968) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276964839618) (lf 139650460008506) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608643271) (lf 8560145011103226118156) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112709673787525) (lf 810740301231980584) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727649128457) (lf 8043591156435308150824) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 128658162139236) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 8191327230915257237530) (lf 1974385) (lf 1974385))) (node (node (lf 945853788618653843) (lf 16107266160) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 7583703085) (lf 8265096202707324796972) (lf 7583703085) (lf 7583703085)) (node (lf 103367511405016791359471638) (lf 8486511200076538052698) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1720444884832141406)) (node (node (lf 32437673631771) (lf 6862999526919656341528) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957843482) (lf 9371909858729212428340) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025162911) (lf 7453115184498247565320) (lf 123710025162911) (lf 123710025162911)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 774704905868115996) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 8855464078357723643962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 7969714097152671875092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647215) (lf 1026915282369413164) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 123156577386536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078771728) (lf 981896877006602316) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974931) (lf 8560081975002093977638) (lf 974931) (lf 974931))) (node (node (lf 99516339658901) (lf 1080980467862077524) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 1080958476622889004) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 8486529217773582450784) (lf 48934106603545) (lf 48934106603545)) (lf 3514795)) (node (node (lf 8043618172539944263818) (lf 102264782405656) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 1080962874669400116) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 6125039683181291503624) (lf 53332690018385) (lf 53332690018385)) (lf 3375425))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 1026915284316078212) (lf 117658213859356) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 129207314784459) (lf 13691191372) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957033566376) (lf 8191327227616722354196) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 7600842271574581133446) (lf 98965375615028) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 963862687287787560) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 8855446078252865290324) (lf 6107619411) (lf 6107619411)) (node (lf 991349) (lf 8560172060188781084734) (lf 991349) (lf 991349))) (node (node (lf 84023517438318590189256710) (lf 1053965467436007520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482901) (lf 8043618184630142189620) (lf 1482901) (lf 1482901)) (node (lf 123159866687640) (lf 666609718516678668) (lf 123159866687640) (lf 123159866687640)) (lf 3326223)) (node (node (lf 88521223348365) (lf 10201530392) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019321196232862) (lf 128655075131446) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123709555343520) (lf 6124985642184786214924) (lf 123709555343520) (lf 123709555343520)) (lf 3490125))) (node (node (node (lf 756683911430455428) (lf 10201686040) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 100617059360931) (lf 8486529180390187106332) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495237412451287052) (lf 14362280022) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175128751) (lf 6272613645666841002010) (lf 16175128751) (lf 16175128751))) (node (node (lf 10805715081) (lf 1035930178205564986) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 98967589650476) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 9371927891819419615318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114783959)) (node (node (lf 2214797333) (lf 702645112806801432) (lf 2214797333) (lf 2214797333)) (node (lf 450585) (lf 8486421107193269551156) (lf 450585) (lf 450585)) (node (lf 1826911) (lf 1044931878828441648) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 12819095707) (lf 8634040080386325397528) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 9371972910223507357750) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 7010456379322219577356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505680) (lf 9371981900930087698456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 8412670162993851039802) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007367) (lf 720657306387398676) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552835717) (lf 1026913083346157608) (lf 112711552835717) (lf 112711552835717)) (node (lf 11342766217) (lf 810740299956912168) (lf 11342766217) (lf 11342766217)) (node (lf 14966989007) (lf 128658296356966) (lf 14966989007) (lf 14966989007)) (node (lf 202317723467824) (lf 8560036935707285307424) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 29139004497941) (lf 1138808) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390276241) (lf 8486466138791496826924) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804250415303) (lf 9371954915616207143002) (lf 135804250415303) (lf 135804250415303)) (lf 17114783967)) (node (node (lf 85232590957989897410068490) (lf 8043591147639215128600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824107) (lf 8634058110177997701172) (lf 12550824107) (lf 12550824107)) (node (lf 140202699612375) (lf 5682263782215928414216) (lf 140202699612375) (lf 140202699612375)) (lf 3473717))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 15369314467) (lf 7822230220953321111580) (lf 15369314467) (lf 15369314467)) (node (lf 1663051) (lf 1053944575440011322) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 8560036929110215540756) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1302673) (lf 819754097288069172) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 131952670539816) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353741) (lf 1035940072535146572) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007667) (lf 8560081977201117233194) (lf 1007667) (lf 1007667))) (node (node (lf 117110136316053) (lf 1080981567373705302) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 7527091336166825705524) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1080987063925211232) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 18143888236565) (lf 8412553050711841521688) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341879) (lf 8043618185729653817398) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 8191102041038283653128) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 131951865233436) (lf 56627600613411) (lf 56627600613411)) (node (lf 8043708269824413548682) (lf 125358553464916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355992207350703931434) (lf 972865486348091414) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 3288473613) (lf 12214919222) (lf 3288473613) (lf 3288473613)) (node (lf 11879686315) (lf 8412724196293774934056) (lf 11879686315) (lf 11879686315)) (node (lf 14295916691) (lf 8855464092651374805076) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 8560199085085080240196) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1144039659006836836) (lf 1253401) (lf 1253401)) (node (lf 3691307031) (lf 9371783757939645825076) (lf 3691307031) (lf 3691307031)) (node (lf 12765696389844703002698) (lf 792710508083281932) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211543)) (node (node (lf 2214846491) (lf 918817894920978456) (lf 2214846491) (lf 2214846491)) (node (lf 516129) (lf 8855355989767643299894) (lf 516129) (lf 516129)) (node (lf 7181492323) (lf 7231790286609372577804) (lf 7181492323) (lf 7181492323)) (lf 3342673))) (node (node (node (lf 221195) (lf 83572212826136) (lf 221195) (lf 221195)) (node (lf 8486285992611741450374) (lf 9371981903129110954012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 126458467762266) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772475599) (lf 7969714100451206758426) (lf 15772475599) (lf 15772475599))) (node (node (lf 14027071633) (lf 13691347020) (lf 14027071633) (lf 14027071633)) (node (lf 1450159) (lf 7822257251347178405932) (lf 1450159) (lf 1450159)) (node (lf 119311307415701) (lf 9371954913417183887446) (lf 119311307415701) (lf 119311307415701)) (lf 16577650871)) (node (node (lf 5972893705) (lf 7895963151853741735960) (lf 5972893705) (lf 5972893705)) (node (lf 991285) (lf 8043735278220454035508) (lf 991285) (lf 991285)) (node (lf 69825364451415) (lf 1044942873944719428) (lf 69825364451415) (lf 69825364451415)) (lf 3244321)) (node (node (lf 1318945) (lf 8265123213309972791320) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1053942376416755766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345245998456930) (lf 6493974566855176880140) (lf 1603345245998456930) (lf 1603345245998456930)) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p35015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc3d84e6386b60d7473147d38f6a1f4a3bec0431eb91d3607480831fb216f43be874ca073021c0fc902a80ef016c03b5037821a00c279dc0431e7540d611482569e4f01147935033860a1a523a9c0f700e902e63a980b89fb3123c7ec5031820240be24e80d6a05704043a2c49f01ad02563a280948ec30abc03b475180a602e4029874d0ea2213441f87390ec201948158154a05b1724295502b850a0d6413e502981023f6a813c7c30e7140963b487c4a0470bcc7d250218202407a3e8c84f0fa1407e04482f901ad118e0458462a03b0a3480dc05301721d34426873900d200147d34fbb81723eec0ab47c781721d343a8884d107e1ce43e38067000e109a80cc5490831119e0458466a02f017417d80d6a027079c03f9012a02b0d84354501382160d847ed5011806a0252397c0e5092a1cba807c48f00a60fac214500d80a610a2805d00b01711f663ec84b4a0171d4439e80688eaf1d5c05c500980a605a40ab50078e7a1f72397c29700a61cba802c74d01713e9e7d38266a00705bc3544fc582d2038c14482ef0d513ec6029803900cd1e262dd84b68d53014c35488030f12099400780051f611aa602987410eca3f12195c6a9065540067de876a8f2b200c3ca4fff85fe1a523e6c7b50f993ff6352832e8e8b1d1405c4ffb845609523a7c74f01713cde05c84b71e6e1d3239dc03700a6038c0df80670e7604aa7fcc73d0e8d3fde0858154856f0e3c15b4ff589ae15e42b04f9d80ba3e727f9c2fd07ad3fc604082b68f4f218c3c9c8550f4d1e0e41587928e971e54401874a85cf021407982e70f053fbe17d827c9fdb1c4c421885510a51cde39b87e69f3b0bec7ce4feb90c61fd642a87f49fd33ef43c84845908e21123aac75501711fb63f6880f10d11f8e42a87e29fcf09d41b4471b8dd615f438d475986720f041ca41d781e2075a39dc759109e1cea7f2cb2b0afe2c8a7f1c4a101ad3f8625685ae8e6703bc3994f5b80863d6a7efc5c70a553f7641f87848e7b20fc39e4fdb80aa02e47dd815c9fb303b405c47a590c21e9278cc6c70e263c6441c4fd790be1c6a7e6c6d71f12217e3898f1910bd3e8678188108f07012405142b98102015c1138fcd05721e0c3c7c84f0f1d1e0602b8fcc8e8b1d3442687448e67021401f80a28e531e043c487290e661ce43e58fa09fab1d4405c472f81721d343a887290e5e1ce43e38fa19f4201a27e9c83f0f8d3f463c488030f953f3e25285b29f9b089c1334fcb87d6144c2174fc982de3e8a7e3c05501ca0a4c0b780b90e9a1d44394872f0e721d847e2c0650006055279cc0431e713f0e0458fc18936035a7dfcfbb01713ee67dc80b89f7b20fc3b04fbb8ec220fc3a84fb98ea63d4c0aa4fa1800e10a20ebc08503ae3e823aec84d0eb93e8e03280b91f461ce27dbc82b0ed93ed60f2815480eb016c03a4fb3909a1e02039c05b00e51da642787688f8721343e1477d8e521df410541b7810e06da3b1c76310561e1a7d8c15500ca3ebe3ae884d0e710b2e04482ca9e93022c7a44fad8e661e227d5c30706d93ea6431882590aa20927d3c78901721ccc3aa42cb86060b2a7d2c22704c93e8e426874c9f43011c0514f9f80ba0c1c7cec22904f901e602d80789f370174183822904fd3e6643388338d3a1cd639a88329e0b1b8438c8f050e113e5e00f802f04a93e560228f2c9f2712bc24141bb810e06ea1eac4a90b9d0f4e1ea80d107a53e4635584a10d293e3e11982350da91cde39b884a9f1b02642454f8b8332071a7c4c6e11ef13e1e07f821e9eff1c4c2e18f7f10a53e167a680309017170436d84d310161f9427a4f838dda1c6a7c0c5bf0fc63dfe42a88089efb13642a58f7b8272140a7bcc70b0e3520ee41d86c69eef1dd43f2c8470fc91fce3f988610ee13dd608986d49ee721843f94f7181fa0c9a7b7cf6d0da91e76423879c9edb00ac01685f69ed70c0c1634f6986020b227b3c40f09053d9622b84829ec7217c430882c899f2114423880a898f131c06184ce9ec3006c01684189ebf08ac17082c69ebb016c07c82a900e53d6e02d82ad00f13cce1fa8f329eb3022c25183f508cd3d5e02f84370df610d27aac7c91ea720ac3b140cf8192033c0184f518db2180c7a7c713102a211c42b4f4d845a08bc36a45278df6149c02f84a3086d3d2e02f84a308693d2625284669e8f1aac17f8f45895a035a7a1c11109d53d0636486cf0a510d5601683f107e6052c1aa86d49e7f03dc02d818700e9088e05e80cb043d087611180bf04393cf6068821e9e77016c07c82a900ed3ce602d82ad00ed3cde42687d89e6b1bd43274f338116128c22f452d8a5a1b2c2934f318a52149c37d8f2e9e4b022c1f78f249e5f12742d6c05f07da10da2d4c5ad01a616a2796c05b01f601da795c1f50b96127c2d74f2980b6127421b4f2780b603ec03a4f2588f6126c22f4f23893a10d2790c253048600c278fc70f08863c762af8f1b8e261fcc78cc86110a13c5e11882c69e2b210c409c85510253c4e16a8f118e261e6441a88589e1f1b4c3658f0d84ea0db2785c6d30d9607dc1b54f098e1e110c2b24f078c523be2782c8411e07218442f4f01822a06d277fc4dd09be00c277ec3170d413bee388833907720e4a77cc23106020a0a77bc70f0af2135c2af4ef5979a14e45e84ef3862e0b52384c6d70e11) (ReplayFast.packedGroup 6 0x19ec06b4217842e083c06b50d983fe174a86bc31705ad435609381caa1a7115c227868ea1a3100424150cf904220f2866c7a50ee1432e42883370f4a0e62864cfed0e113ae642288269cd7081c0e44e639cd6398c1af8eb8a18f127c26280d6a18b129c34750c389aa1592860c0570f963f4c7d68fd50016099a85fc08501e2035a85ec01b04a942ee02580a4a1730e3c1e150b788c6119c1f7848aa10703fc84150b58852409c0344f01895207c42908f010ad2085c2d550b383ea03fc3a250b180aa144c4298f5502b942be01c80e5052e01a2856c039085242ae8138066a1530bfc35384a10d1d39ae7318e6a8b3b1674853c4e10ad93c062b48f0086570aac19550a586ba055209bcf4d009a04dc1a686d51e9a00c42f4825aa14707ac1b08154a143182420d509f89c2162c2b641cf821a07c40e781b28c8b1c1c322509d836606dc08a856c8f230bcc113838f06c21e4281ec5f52079189630f86250da9426e2ca85cea1330fe41fb86d4857b1e3c15e4ff786c23fdc3b18264a12f0a348115095a0061062849c49d086d424626c85008f231e4415e508f895610da846d05d07293fe637b85950e49024e01a847100ce3fe4049508b803201da844c5e70c15421e1d683d6a10b0bfc19350838b96087a840c38f03ce066a83fc2fd03f640aa7a2c1fb1e8941f6349869120f717b4334507987ce109a83bc66f01ad41d63e7873900d941ce0288418a0e3010c03b506fa0061072836d05d072541ae0098428a09f12b4827506987da10d27a2c30b1e891d6e2f3866882570244095875b0e8d419e1af8fb520cb1d8c1355007a00e12ca827c723209d418e1af8fb4a0c30cdc1c9505f88e2024a82ec7a510a1416e1f6851b086941661f68418a0af00bc20d50538f9e1d5c39c87cd20a541567a68256a0a701a40038426a0a3144c0ae47d98f9e1f62827c30b0d25413633485e70bea096a1c8c3911e31412e39185b2a0933d3412d4861895616b23c8c8610f21411e18583d0a08b1ef438950438956035a820c1d9014540c6391830b07b1404e7a78600a0230d7c81187631f6940363ae8fb481df03bc03b500987da106a802c73d00d1400e1f983f10da93f5e0328faf1f693f3642f871686df070c1b74fcb90ae3f1640685be9f4f03fc2644f838fae215a782c04300e921867ee902290bb05a47da476d80920764801436f82121db21b3c3670d9a0dba3a8c26b1fa210a204ac05d0ea101f603e809490b7015c7d348598e163f5a1aac04f06a91cbe041872e8e53016439445278a4e14a23b6c2f50ed91e1602b8784856f020415b478989261e2242ac2f72025214e24b8fca8e77042439d484f8e163f323b0c05f0ec1213602f9030908f0784804483f83c23f1241dc491201920d603e901085730bcc15c47598e221d62415c70b1e0920a63858f8280d3014c034406580a60192035c05300d5019e029806680db014c036465f8e1a197a32ec70d0cb9196e386865a8ac71c3c2b1455f8e1e157a300c6d90c01066e03f819a84cb015c132419d80fe06720cfc07f033d10ae02c842a88530164214409180fa0242224c0830891109e02c8426885f0164217442d80b210b2134c05704d109b602b826c84cf015c133426b80ae09aa0aec05502b9055e02a815682b301540ac415b80aa056a0aac05502a9111e0418446812701f40494473896211ca1a9c6dd06a513e636d84f889ef1b6c27b44f58db613d215ec0810579112e041844a8e2f1c2c38b43938e220e4a2b2c70f0ac91586387856087331c441cc43978e220e5a1cac711072913ce36d84f28e331c2c38c471d8e161c7215dc0810575180e36c86028bfb1b642fe45ff8db217fa411c847107520564238814901f2154429477390aa1dca396c83f0e591d6e41f875a8f9f21348024727909a1c9a3dfc84d0f9d1ef63df87bc8f5f1efc3d747a38f7e1e8a3cdc7bf0f351dee3df877a901b203c40647fb901e1fea3f3c80f0fcd1f5e40787d68ef3203c3bc4821906a20a240fc835103d1f5641a87d4902f20d440b473190c21cc240ec86110452016430881c8f6b1ed440247f18f6a1fc23efc7b50fbd200e4018820900320ac40047ef90561fba395c84f0e551c4e42e871290af216c389485390a61c4a428c8510e2520f642c87129073215c38946c7907a1b1a398c8390d8d005639880148e5b1cb400a472b8e560052393c7270029408e02b90229f6b042c02a8fb49fdf01747f74ff58e1e3fd238dc70b0e353da60448f689ed702247b54f5f81123d7a791c05f1e45117e045845e8153021405440a7810a029a783c05d1e0d09f602e827c88c3022c230446581161192141c05d05050a0602e828084ff017413f42cf81120b3a163c089058d0b2604482c89e2f022478b42cd81120b3221bc05f086d01ee02d807a814b021405240a3810a028a780c0871e0106d604381b48367021c0d941b9810e06e221cc05f087110ee02f843a886b017c21a4f4b87ea3d2a81fc0fb1e713cfe0228f3e9df3017477c503d8be600c23ccc8350f3140ee078821aa00703c404282e901451db604081e7071e1db40cd4ff783ce015c1b08ff69fb3172410e443d80be10f27aec2891eb91db63b682bc9f4b16bc2d8878389c215ca3b6c7830ed91ece40187b29ebb039480147b186be1aa23c2c2f703ce0e3c7d283c30f0a)) (q (ReplayFast.packedGroup 6 0x1a1c06b888f17be13042e9821910f9223e5f386b30d6a24fc428881d134502863718ca1014219f465340a1871a0e647fc830b0b2a1b9c05083d103e617442a6887d871226c2050c3991ff20f3c35c86d70d660edc8368bfd0b2a1b8c43e80c309421a1c25385d30b9e2cc4694854d127e086c65e80a1090d21f648b86df07323fe42ca830b17fa19641e78c2514de1ae436b86b3076e41b443e88b9111e173a45cc3991ff20c2c36b88b901ae165407f888f0ba122e6494893f1295223e36b83990a9a0e24501893f13b921f61c68cf30982035c00b8021126e22e44a5915103760ecc2a685cd028a223c43e819904023892679c5d30b9e153424390bf01e222e41d9821a984b119c7ac84e30a5d2ff61cc8ff9076e165435c86b30dae44a40ca908c97cf2fe433e8bfc94df15248e443998dc61b9437386df17ce34241cc8cf30b1e1c941db83c90cfa30945378d0e99671ae435a856f0ada065421f83950f56196a537c6d70d721acc35a871310a21ebc40e83950cb625060ca843f0ae10e6637186e51a121b9c5f386b90d661ad436b8a6f079a0f3c1e48399184924fe35986b523f10e664a0893f0d0e19f406b8d0f073232cc8fcc44323bb20f45c9c8210cb52c863d687fb0ac129be37286b50d6e1b7c35c86e31a12250449f86d70e4a15dc2cd85990d1219f406b8a6f184a0ea41bf8b928ff320843fc4a6f9a1e3c7c65983998982343c2ad8a6f07322c8404d8beda16e121a537c4c10ab606645378099216e47724d1cbf917da19f484f8bfd087e196a4bac9a323f225d40918a68a3f3047c09389e29347268c5228121170547de02e827f004e035a3f9c843102617f20e4c5610fe607228fac6e30e1147ce26c91f18dfe1b528f7c5dd0bf947b637f91eb89c215b488f852ea3d307cc8a451e78dc21c22277c6c109de1802890d1210eb5479622b8488a22f182c028911688f3023c41e87d508f1478e37f8524a3c31774210c4210cb53e0e2bd855e88e73e0c23951df8bbe196a8eec4c10132121a8edc54f2229476602580a8a0f7022c044907a9063205441851d78e161c3447e866d11f146fe0458089237d47562ef8f18a3a71b6c19c83c11c0147462ed86d91e31473e04580870ae147362588fcaa397452c2e04e25824238928e4c4d90b2a471e37b8528a38b3c0c38c46c78d8e470e3f384f2a38315dc42751bf8d9219a28dec5492201072e0e58712a377022c04284bf090d46e62ee85fea36f022c043858f0ae146d6221855ea363135427a48898116021c8d84879911246d4439812710f146d6090811f1191222643788830246222232fc5dd056a110c32f51b38f461fa28d8c4db0ae546be26c854b0a0546b639f803500c946ae2bb8724a35320f439a869a87330ad41cc865d0f5720843d54833906620f28d3c83d234b205c2fe51a3904219728d0c5e50da9467e2ef82b5233b433c32e519b90be1c6234fc83d0e6a1a7a8ccc54d23213806388906c9bef02140438e011bed463672481c31c2938068c68e35038638026fbcdf71cf5465e2668486928b24c429f894491830de41bf88c08e6f1cdc27a519589aa43d28c9d0f309e546462ca85d0a31f1b5c38488431c53204c40786bb0bfd37de71481c51bed46360df81c11bb9462e0e18e02a3130c04118827ea30f3ebc0aa518585f608a414e827ea307136428085290a5612a42d651818e1645fe407886322d941b615a906c847308dc11c86d4a2fb1fd440485c0a2f708a4150827ea2f3446c1d980a4a2ef17242d8517582163eea8b9d12908cd07be17b81ef1fa905c60b8815aa2e316dc2c4516f83ee0e8c0d9516d8dd21c628b5c0fd22d307cc06b516781fa45960fa80d6a2c712ac21d516185f20b748afc22b058d37066e08dc5051a3ada6e0c295050e0a4c6e0515d8c7a32828adc6370c6632628acc4e30a460fe436a50e989c243a28abc5dd0c014556236846b1bbd42ae8558426a2a7379c0b88dd09fd73fac2b0515180be14b28a7c0ff01e237927f8c3f90c3e10da3a5c2d301221d2c7f8514d8c520a0a8a5c80d10ad4526044830301ad451e083810b1ba53eee02a8fbaa28b014401851438bde450637e86d4a27f0354061913d84fe007403b513b8a3644e6254843aa23f128c88f4fbf83c23efc0ad433183ee0e8c18183d086530cc40608328a26f176c2ff513589a614cc27a51338c2a2014408486589a62192898c57d225f1c6c896c5c12257203443448658a661c6c27a87e510c944a6270856e829b04340d94147829a006c0a35127876e1c6a3b9c7731011449638987af072d448e26d8500a2430c147af511f87ea10da210c5fd102a209a20bc417003e108288ec83d0e6a1a8288dc0f5014d4466025847f222f0fbc20c511589b6140a889c7e3102617f436084f2a223136c283510f877a0e5a886c4db081e141a885c6ff0a5d442619e90faa20f13642824f119e220b62882c83d1042197a881c6cf0c1601441f88418a20313642814797903a1e5a87fc4570ae543f625f85d6a1f71bfc1b550f98aee15ba87bc5310b9d43d627a90f38fce215a878c4570ad943be3bc8856a1db17a430550eb8dfe152c29450e9835215ba0e5c77b03951fde3fb87e509e9439e18183d6a1cb17ac2f48030a1c712bc2df50e189b615b286fc2170ba5437633d867901ae085c26285d2a1b7) (q (ReplayFast.packedGroup 6 0x35a97ec389134d4bee3f38818a5f3129c18292f7859e00bc23352f58a7e324a979c53f19194bc631b91f4a5df14fc64752ed8d8a13d2975c379168d4ba631e869ca5cf3554697870b1e354b9687781cca5c7176c31891a6a5c343cc27b4f1b9e364b4a412c825105e1a6a96fc5df22094b763748716a5b70f1c1b54a2386fa288a96cc2f70f614b5e093812312f14b5629c8c58a5a713547c152d180620d2c967c4e50da933ee2bf8cfaa59b139488552cb80a21072964cd3d0af634ba963c37b06fe2bc2514c38714514b167b9880691cf0dfc1b988e6a08b41141f252c386fe3382960c3bd18714afe8f387090dca2e5a897c57d0a660ef4103912e90971f9c42591e6a43314cc0938207243244d295ec05109154aee1b98bf4a5730dfc1b98bfea56f20844338718a56b2eb41bc8b48a5670dfc622496586fe2592413c823104d4ac636b86db17114abe0f8821aa55b104c24552ab883a122a882c70d22094aa6103914aa54f0dfc67552a58e16203c42191e6a5471acc40752a194c24a7e31e8a5ea53b14fc64d529b8a7e32a294cc8430e114a5e36c9280a52b081c0e3529386fe27aa948ca4906f228e2947c23106020b3a71ace3307ba38d2946c0c1017e0b3c01581b2a51704340a552898a7e14cc63b528797662d361bc8b4ca50b191c34a528383e2087a940c70d250126564d4837913294a062ee9104a1971c44865527f86fe2a020e5c6db024e072a5adc7110e1a2d6a93ec8d506f222fa93dc37916a12a761c38a9ca4f314fc5b951718e161c345da5133967a0de45b9409185e20242850c05121413696318913297fb039c5fe47b1851a1ec24eecda513b907be02b81eea2bb124c8b84dcb8a96372a858c1ed216142e617a90b89fef0bdc7fb4f5d85de3d7228bc6e50a2d252e0f4894a87330e241cc505f8c664572070c0e120bd45ae17e916aa2ef07d48bb432b82020caa852c1eb2149024e0708092856f0bd415b478981d61e22429c05910a51cee0ba873aa473014491c5227830e489a912c1f92449485e3189136a29b0c248a64829877e20a2818c1fb206145e607a9178a10707d4841476181f21d8241ac0db106915a60fc8568a3af0c0c90b40ef8e22475a01fc03f01dd3c5e1808f16a4ef012412d527588c6118426d927387de141a0d4c1a90ae149c6256926f860a035a82dc4a920b549b636e8711107949ae0d49234a0830d0c1b447c78f8e000400690aaa00b03c48204871851a05bc4384269a00a09a2934c6d10c59499e0b49014a4cb0394394525b87ce00e4146835f24b61ce43e18fb3085202dc135526386be237a7d7cfaf00cd4986369836c9f3b0a747ce525f87ce10aa92ec4a7060a19943474729a00a1ca292dc16f00d5496625681fb0e4616ba471c22711c5149637b84e10b3e149292bc59f22514956026814aa4a70e241bf8996a41f10148ab45178a6a134c28b518da31a3a328c5d20f231639fa928ce1f1b5a05946d34d9d8dde1b943758d5082f705ec6ce524f820203f42ea46398c7218dc3218aba8c732b0431c8ca2a49b0dfc1c48998a4972dac62f812714b5492637f836ca48f326c3218ab8a48b1014557524399ce101465f52418c6218f4651523f9936456c64a523d8c0620c434e4569822a15a291dc76302b548e615582dd0c1248de1158256a46b136c2b7523383f20532918c6d5200648be2f88030a45b0fb4791522b8a7e463a914c619211d3da61188f68a44f03dc03d5225894a15ac2d7468d84520a0a345c68b01aa1a32899c5db226644da800d001033d3cde17880ed0d323cda911c04b014548866d3816f1c41487e29b853b0a7a336290ec3351e31486e26a84f2a4331f8c40485c4a297452c2e2521787363d7a90ac1e101d23eea909c3590661484627586d4a41f07140df8df8a41b153c10d520b83da48262898156a40f1bfc1b85205819600840e9839d0365480e30586cf0a0d480626c850685bf033405e82df065947fe1b0883ea3fb16148fdc7b50ecd06d61d681b4a3f3039414482ef0f9e3eec39c800300c947260108017075e0ecc0a15183844e216a3c0c2f30f01372e37f91829b33372c2378d98a2eb1b3c364852aa16b176c2fe501585ee4052856c1e11ba13efe3ae81549b631b8438b4da186c20bdc7df4d9f877a3e226c8c1e522e9363e6c78da11b1a07046cf4d8f9b1e36440e18db09b1f07140df8d8ea00b004c00290b49f8b07fc0c44fb789a613ca7c0c3e721593a7e02f84d90a553a6e0b58d9c9b5736ac0b28da09c3f05f40bc816f1c3d3896136876302b936e67e288688f7b1ef44354db79b6e0a2c6dc4da585220a5c74d4d0f9c8e36941488e3a9a133e042794cf38bca18b212cc259184b0ebc12b4bfd8e7e1f24213800700cd2fe6177885a8f6305bc3d847298e52099a5f3c2cf07560b225efd0050fb92cc602280789407033c21b49dd9d4e0a2474f49b192ee0dfc4b749a381860304391869488ff11fc3a5c3ef08bd1d2608481c3033915a62b481ba81230e3c16980910336000c007874a81231dbc7db87950e920adc0028090929715740cf474b85da1d2a49fc1e50216057249bc4e312530ff436a48e58ad63cca471c2f304d922e6027841a911f07ac0ae487d889e16721ccc38506fa2a7a050c0a118260e6436b86e70dc63fe42ca83c9061623941e588e317f2) (ReplayFast.packedGroup 6 0x4ce638686db1a723c6c69252b9a342353436d843f23b94a1607880a2a3430dfc4ba4fff83962ebe2538462974b04844d54b8f917e4d025a5c01f200925d636d843f23ba1c3436d81cb087e2d2c1d5883910a21f947b98fef037a2e6c5d784d525a6157c5d2857f097e2e3c2e785310a9a25d427a4fef87fa2f962538466969711941d583fd16d511de0938476968f049c9ac9156968300747f748d38afa1c5a0e5c1cb11a6483c5a04b43835e0f2c2b786cb0e492d064698b410395234e0e58b4311a64d3c9434b43968e0eb49a78b4326712d261bf8a4c96872d0c9a78673087e049c38686db107220f43f2882106e6196c36085df09ea2f9429a8bfa968f19cc9a7843f0e1a1b6c41e88210cb6177c5a5837917612d0e37b9257073a1c92469d34f2571234638686db101e210c5b98379168e2d245a5853f26b9072e0e58b6306fe319a45fc2ff0d55202e32686aa8faf3ffc35543358412452a0e5c335075a072c23ac37f14c10cd646881cb83961f5c25f85d30b9e0cd40de844f168646840458555042207fc29888bf024e0dfc1b9847511a6202c5ff48bf83960cd40de87d7097e113c2e98b430b9e468445f8b74a34344a42a681af04352d0e06080fd250a1aaa45fd1710a6212fc36d808b0aaa086410888bf172a134c8c984010eda122a45fc37926ca1aac80b82ff0d2a035c45f8a958686235637e836c9017035c1e2830906cd1f5e46a87d7066a32bc648812706e6202c298928917b60d0c8d0480b840e11d44058bff1a220d0c54a44758db61c3438988570ef61f9c0e3847509e923560e587d7066a2ee45d39279040e4d445d991710db6114c045843f107a472c410857d23be23545ca8bb109c2179432386fb0c163d342098030952b4dec8d047d786fe0cd48b88b7516d2072c2298b6f0db610fc41e87d70db620e44229351011614fc103837923ce472c31783870afa2a5445f8b43151e2d2c27086fb1e9a09340184a9586864dec54a91a189c2478c37f91a1223d2a567a58b91152a179437e935aa6f7154427091ed0dfe46829b8c0d10435464e36d9192866b4dc419a9379875a29829b8c37f066a23423cbc5dd22ae17fc200862f09161aac046830d0cb61e5c16d48d1875a28f219ac1cb11a20cd49a9c37f19514bb69768352a4ff13844adc6ff0a510cd638681cb11a2049c36d927f12b620e43ce8353066a2f6a99fc4bf0ba5256e21f9371024e1c3436d844f011610fc41c8713107a1f943bd882106f6477c4ad8ae91a8a4cfc32582750dfa12fc355904122d6174a99fcd39226a4a549a98d04a4ff072c1bf88d0a1ef12fc87b48d196de10fc468927ea56b12fc2e7527fa6e24ad254dc325063a035a468d1710686113c21f9371175a10fc5d786db107a20848ef8bab0dfa2344045927f097e173c2e98531254a18bc1c386ab153645ac7f35319840e39ac16983e4a4ff1b6c5d78bad174a14fc103883d239620841c3857d23be2a6c5c78bab04ea4922907d34f267d2d069a78b4106f22e2223bc08f08ed1e869a7843f26e24c620e5c1cb170e0eac9ba81cb0f411f5602480a88f431afc5c486dd087e477467046bf86fe2d8a0e5c3ad0756072c35f927f07564dd41d583ad03961afc1bf870d14ca483c53d46bfa6ea291c21f93711489072e1d593750756072c5b7837f024e10fc59a8cc1011e325c23bc6db080a1e8423b83530faa1afc41e492987f624a20e5c3ab26ea072a9b9c83d0faf20848ef41cba6e60eac0e5447589a206542b741cb86fe4de436d870d10ae1f9c3eb87130ef6049c21f937b011e4dc40e58475039a065425781ff0ade174c26884f50b7a34e29bdc6db087e477465d5379887e4dc45974cf98a6a14fc67c53778e0e13d29b9c3ab26e64dd69b583fd805e007c1fe5373887e2dac9b8c6db23b94dbe0808326a6db1c34907c6db241e20e29b5c4a708c1483e40a920ea6d312bc35553678dfa41029b2c62f25494d8e04788570fae11da1fec3fd07de182c3268254a67b4d8499e8b88a6c30dfc98153599032206c3d187e726b20d4a948d29126730dfc99c535f86e62fca9aec63323e94d6e13a862ca6770dfc99d4a2986fe28a29acc6c509ed4d5e37e852ea6ab0ff42fb52a7895e173a5c3d2a7170d2d361bf8b4c97c30dcc5f05353832a44a29a8c4e9036215ba3d0c7a10f461f9c38986bd09ed4d3e1e486f90e49202e2be880aa69b14d4639534ba1e613e29a4c4051f6d4d1e1a19142a68b15f48e5534387ea128c2305341894e1a5299fc37306fe2f8a99ec37317c54cee1bd8ae2a6730dcc526533786e62fba99aca9f06ea2d3a999c1950ac54cc65bf8b4117022e245c5857b077e213a997c70d0bba4cb67a785fea3bb1c342ee91dca6571bdc36a52f78182030c97b53298936173a993c08b1dfe140428183ef026600c275cd1df1d724bc2992c63d16e14c8e40a9156a6431bac2bf8858a63f119c24d848aa4e7022c018814324e54c761be8a16a63704c408b531986fe4aea98bc6b71ef1133e2e084cf0e1140de04585010a060fbc81b531586fe3522989c63d195149f636b86d91759073e0e785d092cb0de45e948e791ce49f2469c96511a54c460fb83d6a61f00b400f8148a61b0df4513530b86fa2882984c4e300614c1e27c84ef09e54c1637683bf0e314c0e1bc8b40a6030de45a252ff841a)))) (q (q (ReplayFast.packedGroup 6 0x4b729becc610c762ac2874c59f21d14dde9bb89d6a6f714fc2a189cc951f0de41c38a8ea55b027495653778a8232429b2c31305a94d7e68e84d519b149e65b4927916c54d669268b7326af0df44eb4aa586e62a929a9c37b130d26564d98994a66712942d85197810a022c05d80c9232d4b562699192a5134ccc94492d518cd3bb67768eb50b763bc290fd33325124b4c4f5921f19994cce62e8c910a6a31b2998c53916c94c7e2ef865ca63b26a41bb8b4e9f0714047c18506a62b4c0c5d18579172d4c0e2be857b17194bf65b8864315254b4e2a2853913914b0e4e6853d18d94aee06185aa869701c40c4434986920d2c01849b386fe0dcc1be89b293b727dc22189da954b0dec5525287a63e1222940c8511ee63c22939c3ef08c149ae1a485eb0da936e62be85391b7236c2277c44309dd3f9e37e8fe6a4571284266521d86fe4d7a907c62d095610d28f1c65b0d6a1c62698c70b0e1e34c28e1c70f25c1433e37a9230a1930fbc2325037994e18f464b4bad808e028a5cdc2070b81072e0e58b4da6a62dba13bc277078a0d9a4bacf4f23dd10862be8d008397072c210897516992e1e3ce86c306a52d365cd8421087e2d341d58fef24fa47745d64b4d88422e6c5c383ab1fde10fc9a78b4d25752e1e1d68b869f0704e42ab4f1b8dfa2fd62f886d4970f2e1c1d58bf49def15fc2bd8cfc97eb1b745cd84211eb21c3421f8fef1a4a353469c8a7b0af6081c40788512396218c7b9853110523e0c77b8bf509a2478c6824b9b86fe1b5c210843f07563fbc5cd4d1986f22cf2646cf150e1125d61d68974973f04e49014b4b8a622a0e36b90c892eb0eac23185d31696034c54148b990721e863ce881506a625d4300477789b622e2210c4210eee1e825c9c08f1cd51dde5cf84210396136c2b7819524d610fc207850717fe046468c8a4917620eac2ef8c8d174e4a545c987769a33072c5cf842107561b742078bff24d61c3421f8d1926e629f268cc40f09b6141c64686dd023215bc0ca870d087e3464691d0ef2529346636e8bff0e1a433c8ef8d3a973f10843868b9f06fe072c20784db0a0e0464935856f0dae06541d58c8d10ae1de45b492951479323625f85d303ae122a5ffc5e50c8e182a5cfc7a108411e5e10489768843072c26d926b26a215bc0d7879707562e7c2108b87887e2d3636e91dc8f2f072c93583ab09b64d442b781af173e108436e870d087e2cbc5a68797097e173c2a7931c8f2f49ac53d86dd09b615bc0ca870d1a72215c42882070ef2207494a8119023e140c3cb8531239615f46a6867323be35125a6ca7b032a2d3465d8bff1a7110860ca870d087e49f457c8bad191a2e1c2ee84bf0ba610842e74b8794922eb493e870d174e20e442b8207102a1de45c381c6991b29240ca8b4d16f62e9c5ffc08f10ae1de47354bb58df61b52210c54f043603f407886ab091618bc2008420973f0dfc5cf48b98a0244541f788b8975f09d454a4b9f8dae10fc5cdd1dd16d52e1e08c85070802455a5a6ca8308c200bc011801f24e6153c81b4a838186126c523c5d3241a173a4bac4010232141a3cbca170a9634121a8c4db00a2013428341cb86a2072c5c346f1a3be3ea48b641cb8de2072c1a8920e8397072c9ac89750396291c23186f115062ebc36e870d06a210fc41e83ab102e1e5c58d4a8386fe1bc2523c3510de2072c36e870d1eb210fc1bf8cd119de33642bd84ef10ae214467387fb1e063bdc7c18829199a13449ab8be294470d0c1d3497586a24b0c378c1cb26ca0d445c486f1269e4c0a378c1cb26b20d445c081cb16fe2e2c2bd8b890dc24ac4386843f17062164940933110ae0edc15983430ff64ccc1d344efa3be3ea496e435183964d640e583510ce64d3c27792870db64c544ba8d4f17fe34bc2ed86f10e1e135490e497586a213bc9a78b4c89df072c9b284ee91a3470c40c486989a633d2277c4ef03964d623d0c3ab26e913be27787a106a113be1a8934f0ce6234223bc40518a50d4623b8b9b06a2072c23184ef08c621a426a870b0db625d45d98a810ba6085442b85cf14421f9c298812309e925d6231837f148e174c10a92fc90d32e7c1bf8d2e89df2ed454185d3042a288a1a8cb9b03960eac7f7843f19560d442778f1b1a7913be64686e125a615ec3fd88690e2d0d4638586db173e348c6978d190dc214fc4ba8857107a48ac3f3881706a24c1c27785fb1e3148ae6918d2f1a321b849154f1b8e163c6a9b3c40523252e6e0e58b9b26cb118c1d5936488c7126c23153658ba6129c5a5c467169642da9adc38913552e6e0e58b9b26b30eac7f752e189aa464a95cc27526cd2e6e23b81cb087e4ae49708b9aa6730d4478c52e7907220541a884ef1e314b8621f86db06fe477499c4b9b97361c3478d83ad14852e6e36d91dd17354ae695c837f075a2a1a95cc3ad1495468629f8c7a9e371b6c78d50f7870e2a8223bc1cb07563fbc23b49758e161b6c41c879d102a1f941a986c30d8a4ddc2ff4463897e118a23bc97503960eac5b7812719561c2c36d843f06fe2cd46a48d2f08ee135441c92e719821f9469e90f709e93ffe20292e092eb0eac0e58fef23423ffc1d58975024e1c3436d81cb087e4ae49ac84bf0b9e14c49ad8839102a1e5c589535b8e1a1b6c8ca8d24a6b31c3436d843f10a23dcc64892d31909) (ReplayFast.packedGroup 6 0x16c25a8c3b916a11f0636587c0a66b069c99a51f189c247c2a45c3fd08c1038606a80e0a74b02fc9d25489a88613221a0c5e7068201443055487a6fa14fc645863b156d5216a2682fd064d4216a21908481c3030c193403d807a0382a3ec22b05994eaea3e9414845b1b4411693aaa44348840bc81651b594f2e64893cb18cd520e0fb81baa17b00ac85e548187de00c2a3fc3ef094e117aa3acc0b0a7e3012836c70b25622c4ca12906d174230bca3a8d2e820f041c0ab547d8cde0ff422f506d962615ec60a88590d721ba48368d4e9b8337046105445a88a2be2a3dc3fb08bd51e628386cb0da63bfca3bc22906d951d619b906ca8e74e8ca305471877e2f6a9d1d43f2745501636986d128094fc605f93f0a8df51bc42c52b18dba4ac2a04cd9d281151be1de8c14a23712fc88d546d8762516aa35d24921f651a6183827e873350bc1cc5333a66615caa33c30b0d2951962548436a8c7144c6c85461867a47c24c4c387071226229f5c4e9034e51849c3857290d34fac43454618ada15bc23081a7019d517e9f5886919a151760d1856ea8b750bc560837b16e52f465e58bd10a7e2f6aa2cc63b1619132626486aaa8af319c8e18c849cc71bf459a86d4998730046aa8cc31a6a110c731545595460de45605453877a2eeaa28cca50c762b0a969c3ed14054b0e96992c2a5ab4b54677544f877a3082a26c0c1017e0f5aa25c3bd23014b569c592d51a2951266338119288f1b6c9a5544596ba0ad45d9543f8dfe4b3aa0ac5e70cd208ac7fdc6690ce20b1a1a0c5e71ff619a219fc33f068200c259ac345287d2cce02e80cd28291b1e59a8b3316062be458d85df0dd20cdc36e86c6a88703040618694a883165c2e944c989421322a1fc347006150f624f84c8a6f70c2413f4c5da6f6271c2a28c5ca8774c545b454399d923b741c78e98a86f16a42b981a326ef12b42d8471d8e2e1c7437483bd187947e602b91f899eb15f467a533ba6ee319a548c37f070e2a4254cd33b153143de87b837f06f62bd2a1ac1a1025a08340ed54338dfe13941a386d4977f1c645df871682673bfc01881330a0550c61bf9278a85f0e1c1bf8a92a5eb32bc97a8c68a60b256c29684e3086d2efe98283bd178215ec5df542d86e62f1aa15c6d306d14c36986935b86fe4d6aa14d10b0aa1432e36e90caa84749e4a03c37f26a70dcc5ed4bbd8a7e2ef2766c2150ba92fee9828ecd0dd22fea766d30528461c62751cba10afe2e524ffc3dd07be3a8a4f8c3b9138527be4f789ff0afe27c2755ca070af227f2752cea507ba0f8c7554ea59d9a0f7c75247c780b21f1a1ccd40707324d4aa13cacd06f62e22a12c3bf28470ef45e35421a4b20d9aa0fc3bd07261e9c38e4dc1a43630ba6decdc105320a541478dbca83b043c08886d4a5ff0d1c1b4421384264bfaa0dc1f307ad43de87b8bb8a83318e455f8ca10c7632b254ccba7070e2a62a0bc3bd22d9505606593c387ae0d9a99ac4e90add34362cb852e954b1b8c6864a8f951e2a9499a4a9f976e0c6454f4a8f86fe2a3a666c5770b9d2f8e5f18cef077e334467793c319992bde273846093ef0dfc57b49e793ce14d42a189f6a82714f44f44d1398ce275c29b8c76999333b451285371a25113624390b7089a3d2258ac37f1745263e58a85350a86263a58acb150a7a26324f3ccc90a7a279a9a6d34d18c5504662d853518d5503e26a93f2a81b2c6c5918537132526561c48994a8171b2c28054098dd2342aa03c39913514b1e9638bb2a61b4c345dc540587fe0d22a01c5dd0cb5500678282b0a7ff190431e8abea7fb1b849f753fb86fe2cf29fcc6e515054fde2028c56a7eb153410a91908de7177437953f3a72a21425f4c6eb0dda2fa27f5c6eb0afe135c7f58716a7e3030c2d953ef90c61c629f6c40518954fae26a84d719993c2626084b901ad1fe63fc8f08a7d333e49f3c53919894f9636c88b8a5031c3494053e386fa283a9f0c6fb0daa48be2f7922e99ff14d467f53df9e3600c29eec4090a0d4f6e028841b005e095a9ecc6fb24614f5e3628560a63b18cc89b49b393664c729eac57723954f4e29884010a114f4611e824900614f3e1bf8b74a4f70dfc93d53cd97720dcc60053cb90ca31da9e4c4e322854c061bf930097c32f845bd5337a66e2e8278ac7091e2a46e28e2c40518a920b68e2882ca78f10042ec8600a78b3c3c4ad53c38dd6135c2bf8feb1ef144b68968f789f534ee47d4871ca78312c48a553bf880218023dec7bd07c94ef63758fcc93df15ec2be89eea7770df450352b7a56e4ee62ee865c92eb1c344ba51a3907a17748d145a38b46113c2b853b7894e24a423353b58ff2196a9d9c05f20851bce3798f18a763426421e532f8db24cba9d7c5771e814eb6294852b095216ba9d5c60b00a209529d4c0c30b614e9e38688568f771cd43dd53a581a613229d1c4e31e414e8625685aa866b1b6c2a083349f2710fc7c9438b8716281a34fc3170d3d4e7e27186d4a73b10fc868539b8dc2472c9ccc3df10b14e5e18b8832a72b3dcc2b04837901a20da9c9c44323bd4e463748c70a71f0c5c34e538d8a7e472a9c5c70b0e1a35529c4c80f10c61c729c3c4a508c11f06270920e8e4f1c3440744078e4e1f04203538589aa15829c1c01d005e10629c0c6b7232545062f291409a631c34698537f8aee)) (q (ReplayFast.packedGroup 6 0x193411f85e70c16104ca0a911908f61144338859d0267022ca40943501ae084c19294ba814f1dac7de893e80470ecca36864d047e008c12681d5014e0eb42ce8137111200c409993350b22171c35583251e8d04dea3680a70c9a08fc011824d03aa0eb42ce82cd132a4c3409b84ef0bca239a277c3ad275621cc43f8ea317422ec45d984ef16f521fe36e837d1382512c50e48738712494c1bf83bd134e26944cf86f113350b36a54854f010a04ca09bc0a7075a51b4326823f004609340ea859d1efa15241fe8132814f51b4326802303aa093411f80a7075a167409b8889296904dea36864d0046029c1d6859d047e09340ea81370bca0b344ca88e723e62cd41fec3fd10fe0df446b43fd87120dfc43942cd875a167416681391efa239c1fe853102665394154818e87fb16a446093cd17d20ff2460d27b20da4c5446083df109d239e37e8275241d0ff667a942507fa2162460d06d1a624c5436b91ca8b3b2ccc4734137a8da193405383ad026e522418e94d50d290ff636e94451ae107562f4840d0c1504de011946d0c9a26547be85a9014e0ff41d683d3047e522418e8283026e330c5f48cf51af504de1d6906d24f60dfc98194e8814f51b4011824d0c9a08fc2f3860b081a04dc44484db014e0eb4a0a8b33264e520459a84ff0293069c08b40a7804651b409b88890c9a179c305840d049a08fc473899502660eb401881391efa505499a81a708b645dc2d881db017e029a09bc3ad2755008ea36864d047e440c09b8bff0bca41642008f610046093488b84190cd600a40a483ad069a265410a923127b216740ea94a110d30aa40c4459d8dbe265410a83d325621674355862722360ac443485310ba215dc5fd4869932a08541e988c113fe34c40c281db032a21a45f148c1a6c20dfc1bc91c3168916764ca821507a64ac4154829d2996533c29881190d4e174c2bb88c11a624ac49a593608293106401480231ec210041d6834d27b20524a1b856c82931544a118995075a0f4c0a486750cee084c4ff41a399ea32ba0a4d423132a0c7415486750426062408c9457136649ea09bd46d29d6167409b81490a6219341d68b33298a4bac1d6864d064a029ca5b8f6129a2535a0a4d46d0c9a16741d6813716665314a7581491d96068c3559443097a531ca0041a38c9a440c11f81a3296e074c7b094810ae53b2e2ce814928da19341d6813716665314a75821503461aac9ba84bd0b8e519c4ff4827866e209a4ffc9ff1d960f8c75441a38c9a08fc192831d014e52dc0d18f61290252820a4c13728da19342ce83ad298a0524975c6ab210f12f47f7c69528ce1c061388366829351b432691030b3a0eb4a62813729d60c7414e94b708320fb40a48fef2562534c1db8d31195e203ca0493ee829353aca36864d0b3a0eb409b831d296e10641f68f61064a029c14e8b3322063fbc38081490aaa5332380d46d0c9a16741d694c5026e52dc20082a9299e04643804fef8dfe343484383668e0334c4958837f26962d8a09bd46d0c9a16744ca813703aa1c025fdd3fb1183330ca12885883ab1aac1d694c51fde085488193750ae6171c0ea818c8e0351b432683ad298a4ac469894c927f6203c4318bfa826f51b4326859d132a239c1d691030552533c09681d5299615343808137011615cca6492b1118250244a1894d0afe51ba2ced46d0c9a53b42ce94888123037c048506da43a4baa2ced4e728da19342ce831d29da0eb48818b33296e3d8411f94eb290210641f6906d25624f2c2b6857729d24faa9e5d2b1279633d49f5d40928dd4f2e1bf943b29d141b6a59910a8b3b51b432694eb063a0c94a7683ad220608fc473906d0b3a182c2f4948b27d6525a2cecf61083252041a680292006167438049b3a7f651c49e54995932a26caa74d4e9109d522ea4583fd27d6033a836d4c927f641b464853fb86f24feaa76d46d0c9a0eb4a6254eb849a51b2a74c37f077a2d4aa73cb7506fe32baa60c55929821542a72c0bb0991538e484854510ed53869888366a96f182c14e94b6a9ab51b418e80d329a9537e36886c906d5240e29e89029af750946bd8858a9bb09c41eb54db8c4e1b52a6cc5770ba1535e0a494cc8047005c0118418a99b0c74a66820f29ab0f5ca69c29d06cd534615494ca8347076c04381a303b5533e10a8188a99b175c2e8903903b5532e10a8190935b0ef44d641a38346035c25e858d0ba5532693d8cae90d321a48c954c784e21a52a62c5e7222e505282cc64d0bca09d4a5e824d20b1530e0fd83d6a98343eca5fd41b031116762b685730b3a07e406b54bd8dfa18b2a5dc071020552e603882b0a62b0dfc98a54b78da23bde364836c8293013c0a44cf59dee33d468e54b5a7d600c2a59c4ad0d2952c60f981daa95f0c1416754ad868649229cfc6ff273d2a966ce8aa4a9572e0490d8b98a95304e410a854f0ba2076c2b48502a94f0954a52c2292491528e19e9142a21f0ad488754a1809e075420c83f10ae5527e15a82d4a93b18ec638549b8b1644a2378c4430de13106388870d188130c638787111861119620684dd0a0d0ff61fe8464a9331ae47bc52cf8df64b3aa4bc573010e00c2363cb1b165613543635481811652027f7cfef07fa4e1c9bad10326ea15b2a4ac6cf0d9214baa49c3bd0729524659a91f0a91f1e0c2b8948d893e) (q (ReplayFast.packedGroup 6 0x140ca60c573253348cc2b65113a2264a6282bc01d20ad52ee02380a8a96f103c2804149829200c20ecc4ad03b1169e37b85a70e4952d6270947aa967014c07282ed01714c6e26d834303624c6aa52c4d929431bfc29554978a9e1422875c4d921d552568de854928db013c28051b589ae46d292ec4ad28d91a96352925ca91f12fc241435b86b6478aa45c089060a269a6f8c1c5037e37c2a44ceb502ee3962a15cfa1144d497e6858a1d0a6e339a8f1c2f704d53f461358fd124bd219e365942a8ea3184417b875081b7036c034485f8d161a3c25687248d5f1c3443388210cb6478c357885e90cf219c41e86ad0e3151c62e780ff0ba138de36d880e9c5f18f44ba4d439a86375a477c8ef024e230a713cde71c56070471b4d439c4e07047174aeda8e2350c5768ae70c6e2b92576c6330c7a2bb26a1c63b0c82190c6a154718c7232b2704c2891c1151be14b806ca8db0c2c3484bfb85122feaa2bc0290835512e0858156a88b50740a1544184720b1aa1ec2391ed550de37386e5179950d605f80d3099549ce24d9272a77b4ef4657542383664f6600d93d8a81b0ce41ca540983f206ca74dc17703fe387c74d540180a200c42069314a7d7181c98a53d9805a106a3c8cddd1ba2374c6eb87911bb14f36118830104f94f2e07b8220a75734dc66e853f1a894dd625183f50879430608082a300ed29d68608429001a004c42d497992f229d41008a1092f308241038978a6c30fbc9c3534b8b1e15ba994c58d265215b259fc37906fe2cfa9a0c5790b814cd697c8b3524914c9e24784b4a62b014412d530384f2095297cc5ef086618b2425c4d30a6a212c27a52eb867a4ba6a52946aa5ab18f4964c6d9231e1ad4359932c962f1b8c38b49918da61b34294498d962e264429f898c962f15142a18b16931f263ca0648318d3620c42fe527da42e49ee41892e8a4cb122c2668451091148c61db825d06d1474e21f84829f4345b47d09216a39f1e941ca4825904a196a8d5c0512901429e2cf90a6a3471b648d1511b85de49927e0c1f1010e03fc7e0511983e206ca805c0532015436e30e85aca1730a7c114827ca12f0d7c84b410783da143c08350798922144483c474581f6016c0fd8744a15712541f58426a0db07940ab505183da414223ec0fb0b8e50f2052c0f5093611f4052801f08bd3fd61db91aa9f7303940344fa581b600d47eb48c592360dfc4624f7783323fd27aec33707293d1e32c868e89f3052c0c74163824e13e20b0c16302c236ea79fc711066e1cc2765c0cd0196017419e83a906ce0db437c83d68e6f1cdc3844ea38a262fa2231c463216d38a6314937a9b4b1ba46d24bfd89222ff26e0c1e7217136861af8f5c9b23199497c4c318e1630c2620c70b188135ee36e927c9ae3015c6d04cc380aa3ee25fdc7870e7e0194002826697d305a45fe8f53108e004400190aa97cb01fc6c84be38db2203a5dfc6d91c512ece1008216973f013c20c49b38e46174a4d3c0ff1fc5269610c859c91d3153c28148d78e22203a464c31707c9167633c90da88ff18dc541421789aa048427a8f771f15076617f91668343163c2e941338182030c348402387620ecc011946d0c9a04cc1d681d90b3a103c0d041d9897e22fc5ff860b0906179c9a041a1a8da19340118133097e46ec3558325042e093411f840b006206840ec8554834319343558325042e22fc1d68215025a15342e98f47095a0684a1a859108fe13bca0a86950bca0a7490742178b9e175c1078f4683b312fc3558325117e46ec10b8593094e174c0ec8486842f085ca2080d691830214045848890ff021c045857290e74c441b546c78a56519429441d38dfa3c320a4cb35287d04ce0999358826f1bfc4ca4133804651b43268133081e2e7a099c3ad0b3a51b4126864d047e04cc30586cf0da217a409b81490062033c0e8c087011603147d291ce826f51b432681330c1617a436886cf047e04dc011824d250e0214018812d022e04b4a36864d0c1617a494381a103a2074c2a8818c83a717a436486cf17fe074c24184bb212616bca4a4149825a052228ec96b06fe2372099c6070265074e7ac8f490a5d069e13893108267008c205840125620eb4a36864d026e04cc04380850116031406380c901de121c1eb948f0b5e14740d381190d8e21fc43985510dfe074c87d487f86fe0dcc474451d8a624a244349422834f032406285af018e0f5c07781a70a3a21ce43488e70d2921a64ad86d321f51b1e9a588c88a3b021c04281db018a031c1eb85511e7e530437f81d386ce1b4c13a8f2f0a5d069e0d3927b12d5069e363896711f623a449d91d3117504cea36864d0046102c1d6823f026e09340188133025a10045f281a703a6154494488c083a704b443984810eda21a435541a79a6204b40ca8113022a074c43f86d5031214c42a886df0dfe1bec28e82a907a6069ca6448c191822cd4277818f053e0db2460c5a91a620f4c460927b25a923063638cf5284a3b6a363d2b120da4c042bd939a834f069c3638ea5177e4b2443187930fc6443c6e041a7a0da3a942bd9300826713a40d38573223211ec22788bf026521fe09681d3031921ce09684ef09ca121ca1a81db0976130c9d680d71e7e0c7418482b089df1b2c3668116826f008ca36864d0bce04dc166c40f0c1504dea368023075a) (ReplayFast.packedGroup 6 0x1a8c83e4745892a12446f18de501161d121ecc35907b134268eb8dd898bb37a4616c1ed1ba1307e25481f500be18646f580ef17be035c07b8d8d0c52375c5fbcda11ba12f7e1858bc587ba3772055c46901561f6e6ee82bd83d63742055c4a5015602cc0ee8723209e519c1eb86970cb219941c684b51bb20af43ed4bc387c6376a5e0c3e31ba92ef61cd83b31ed52ed6816852e928b1c344a24b7b98ba4cea493c9270c520c24255911f086e00bc1fc82830cd20f3c34a4935926a0df41c48b7a974b150c2a28cd2960b0ad48d149278c52447c4934a2f877a307a4f8cbf7077230ea4eec3bf077a2f0a4dac3bf077a2f1228fc51f0a321b52290c5210a463e3a4d6c9f1133726b44da48ada84a0ef445683bf1779254e15b8fe9127d22ae45589ec92932cd487d4927924e18a48b149458e1e1c44616493593be0dfc4cd492d925a39442378de4925b11c42358de291ef039c5ef88f6924f18a418484ab0b4e1a5433486d1046a43ec14149259e46007c8604923a4863512489c01f086d107e028841e91fb013c0a548f788d64c9a479c36b11db07dc08b48e1808a01da45ec3ef083922d610885d0916722cc45a8d950516364a45ac291052e3812459ce131c12366a458c9dd1b6e36ea455d2d7174a292a452c8ab11491fde26a87f70abd22b61de83bf178122ae1048201145d22964c0820712d9228668788a11b520a2471f48a3822606ca450ce3b0516368a44fc3bf28a5226e0cc8fea91331c2c3888c16912b1bac9c8439d873a5132442ce1f1d3636aa16cd117082d03be44a88a305a203bc48f8019004e09541d48387113103be4518895123e0b64442889b01de0e1c1c685f9018e03140458089010e227c45082b50ce622ac1eb83bd1d823a1c2ae884e912b247c45188ad114a2252456c387123d226e48f863b1146226a452c3af06fe225a451c8850496255a44ec4d91769224e00c84f8910b53f44ab83a9123e221416c80ef0e1e1b5c48988af11d619ac48a8851056a1e9477d88e111170cf40e94885a9fe0ebc46342d985b224d2440c70723850b66a788915122e03bc48f82d9115e1c3c36b831712ae20f44518799293d0b6648f89170c86091c44d40efa316255c1d78957075222740778d09123e1b5c06280bb07620b64186888511622c1445688811166203c10f88b50f7214fc10392a907ca37bc2368e7c910b255c684889d07620b6418683a901de247c36b880f107a218c3cc88a511262214047888a910b0ea4442949f1119224e1d48927293e23b2445c3a9123e03bc36b85c3907a1e6416d42d992ae0ea448f808b010e170c45982d9111622148db88f3112522ce0458087116622b48db88bd11e715c41de91c085b322742e18d0912ae0ea4077891f0dae031c062808b010e18bc4078863114a0b648db83d70ae215dc47b808f11e636c447e48f3810a02247068e0b07c223ca47bc8ed29ce24b2479c085011237f484186aa85b3247c36b889d12ae0ea4077883d0f323424491808f12920b62452d4f111ed170e443889d1a12255c1d480c50176087c0428089115e170c492895311e6023c15a8e0b07c637f22e1c957113a0ea448f862f040e03bc9b486d7101e202404580870b86452c2bb893329f2251244ecd0912ae227449a48a3875223aa44ec0bb018e0ebc196891f113a0e1c12588a4913b0ec448f80850112190c4519505062e541c15a889d1c16023c443489d84962272a83c3a904962262a82c3af04962252451d4f10496228a684cd09120e465c043808b011215cc36786692a0934266848906aa0b032406391b70d21540e1bf88c69227244c487518b9112241a49ec0c50176087a47cc7110e1a23e2499c9330a6a14fc49e4933925e14e44994d09810e022c2b885770ae61384268888923764a244808d091211441604781270399389e81286cf10fd24d648f890f0c7a245a27ac4d5024213d247bc91f0cda19ac49a86e111ee1c62707c2b5220937ce15a8df291ef247c47b863311eb0ef447a48f7877a23da6f9c08b010a0224043808f1c1e37cc221819911f1255ea7f88c692ab462c713489f914653c444f4953923e255ca78866b12a618cc4aa4935923e258c319895e90f721ec2a18934aa03103c46048f18e1e1c4447854ff86fe247aa7ec91f121e190444d4913923e18cc48953b588864ed42af52698d9e19a20e8c0c903a134260458085090e230425784011a1138ee14882971c75477636c91dc9d430ef48cd4e7d811602240438ea1071e39f26f7c0850112021c6f7838f1bf938ce13a82b09bff38cc4b4cdff038639e247ec8fd056a25a24a4c8f1056a25226fdc1c31bf51b363669268a9f7022404383c91445409604580890cd1082e26c85490a5507060e0820a90a7214c812894aa9f313842ba54f7a23e424c24353bf89a21b049df850697eb1bd45fa54f5805a139ca04c573281215b2646cc8d23dd53ce227858d0ad953c6044808b0eb553be36b8637106553b620291eea177120485d54eb8bb6469aa74c0e71f61539e1de884ea9cb08442cb85d0a9af049c53054d586fe2d92508c4c51421335666a854513c9282e29f85431415534653581231491283629f854314190c7618e827105613aae2a189f2942308642eb49ef93de3aac50843c18dda1c2c1e0919aa99f0fec2b38466a99b0f2495c54cb89b6))))) (q (q (q (ReplayFast.packedGroup 6 0x49ce6ea81711b192f16913875d178a4824921cde104524532904c1dd03ee07ec6e89147241237a2913c2330e72489c3a9c7531b19489e1199227054237aa913c233205a0a746ed502d81ca51ba5e2c233205a363414e82a11bb637ac0728bc50e7251ba5e2d02d0466363414e8ddb06b22f127dac1f11ba23ed46e94bc58eba2f1442ec1f303ee375442e8dd0a27b05c46dd502d84661d4e0b887531ba908ce8168dd11b1a381489e8232a0b73d4c39f806c945705bc6c6442b82d63752119d05b085637540f98ddd03e2374c82d80d301a2032c0628d571ab208cc1188dd9074e0e3c4bd821325ca28aa89ecd8d20b605a4114842aa0b744f482d51d79c0a363289ed13d0c3637ac4a982951bb544f614280bf01a244f282dc0d120b637ac8bd905b2317186c6f551838ece1f34216505b85323632215ce291bc237442158513208737a40fd81f51d823752215c0d104fa37441ac827f0c1a07740ad87671ea61f3439f902d1b1a01ac003842aa05b05c44a98dba885b144c2164fe98ea636327e8c73f00d5217642e8dd29e730f846ee4f37a0d2377a74dc2eb1d3618343464e9b9d363e746ed4e9b87d602dc21487cd0e8602b4a378e0582de37425e1cdd102de3a6a134c2910c2209a24a9c0f9054641c23c8c30909561a3a153c2a71e6d1e160b88bc08ea70a8c5e1475182e238146ea454782e2387a1aec35d1ba105c68c5807b81ee01ec6f381871e0901ee03d82851bae3ce46f580ef01ee016c0b88ddf0a8e379425087531bc20f9c3c28dd923d20c146ee90b31bd2374424c83610ea11e1679c8deb0a8e3794250807b050a03bc02d878505fe254c6ed47859bae089c17982b30942269c85987848a8f01ec1428dd71e7237ac07780f700b6151c6f084ab2086376417982271fa2035c0fa878583e607c46e88de91bba374c3c8850f06c23fac3c286590c1a1c5434a4fd186160bfc8168ddc8ea7374407b8f051bae410c6ec84ab00f60a1479c8deb01de057c4a98ddb20220bfc6e981f11e4505c66eb8f391bd637441af870702e237942a38de10956254c6ed8bdb23060d9a0b8cf391bd61c1c6eb8dd106be05c46f086110a22328c5ed8c770d9a49220b8c4a10ea6374403d815f008a14c41428dd71e7237ac07790431e5e48b46ec860d0a16254c3c08fe91bb607740b8884c8ea701143a945b79e76376a03dcdd700f6376c2db8de10956254e79c8deb01de03dc02d905b17be035a2dbcf391bd60a2c9138de705de151c3088de51f2a377c6e8851106be3f4203dc0f70b6e061c03d45b79bae379c02d8f391bd603bc0ec8de905fe03dc6e8850f065e3dc435382d11bca16dc6f084ab208645ac7918dd91bba07c4113836112a6374a7fec2ff1ff9470607b9070a31703dc021829f00ed460e02d8f391bd603bc255916aa0cb41940ad5145a23e378a82dc1f31789410e25580f700b647a41828ddd205a0aa416e8f70a05b0f746ed4f3981ee3ce2712c3e11ba9002e004800b1c49409e11383611fd709b43b1893e82e318342858dd7044e379c0b88dd08f0f3744306850b044e379c0b8c171061637720b8c2eb018207ac1b0826d0f0e3d4c0ad817102be01d46c64e0982d237424d1c3070056044c4d186d5287e1bec14149a3820a00b401581f7010e142c183805d0d92188414183591c1205643b387cd211e37849668f45134619848558de29c1337440b9816b02de379c6ea8d8d1c1203dc821852e9eeb1f0c3ae8f7506b237440b7815a9eeb3c1c77c8de10c1a10b23a6c359127e37420ddc3a30ad2017c0fd84a9229203640dd8ddb01f236343a687d38f62375a3a6cf17063e4f348c486fd06c6188c36a41bb874615a425481fb22921d346f18f4b0ad64bdc29181bb0cce3dd23a6cfeb074615a425481fb2292036418180550106123c3ab87d30e9a379c82d851b1bbe455421a83e9089200bc810c659059d1d3602a83a3011205b43a681bd22de4a34198801b005a17b47314feb80aa447ca32913b1bc600b46f3916f02da06f43a64fe98f0e3d4c1af815a9ed7003c1334f378c3a44fc21b4f2380b603e406b4da386b2368c6e84ec187be377274dc2990852409c0364e8781020bd47ea4c1f816a124424784931bc2378c6f4808b26ea076460f8dda9cfb0bbc1798ddb20423762728c4a10e46171c2d84e3b9e96378a70fc3df1ba9383680191449c1701740328033045200e401890031bbd38260c385c903ea4f2a702cbc301f23ce26fec7150b1136ee5e18dd49b6f08a414f827e8e8b12643a28de88fe3144c6e847c981ce01a23bec2f11bb916de2a38de7030e1df22a3c0ef01ee016c24880591b6e00341f58de30f92129c6fe8611084a375c18480d71ba207740fa81f31bd237742db8f371bb636ec3b3870702e61fc42a34dfd89221fbc2164def845209626dbc4910f92109c3f7c5111ba11f2607780f700b612443e487cb1fa63d4c7d687dd0fde36ec6ed8db7096d36ee07b805b05fe07648b580d71bd237740f88dd1228e0d7482847ef8f921fbc2568de90a1a16dc383854702e6374225bc0ed0d3212da6dbc5b71bd207d406b82eb060a0c246ec8dd7044e1844145826696830a8c5a080769b571294a674da382d63ed26d0c35f1ba1366e04091829b2b377c6c9c47b24e5343e0fd849f00b603ec8a4830b0e463d1404580ef1bd6) (ReplayFast.packedGroup 6 0x941758021001e035c164802d003600ac1a482dd08fa0a0c347827f0d2a0c941e4877d1bb511f631094da85bb00b4012802100360d241c682c905d60414015800f09d204542728dd108ce374c6f182dd0c1a18a46f0839b10a6412c6f4439b87563da41d342dd85061a541e48be714450b266eb82f705e637746ec839b1bae0bbc6ed800f004a0bac1648f231b1a0bdc6ee802122d6375423e8de505e6376405b80ad005a00ac167866307a2439c1a3943f0e4619f46f484391ba23a8c6f042c99bae0bdc6ee82eb001e0b241eb82f31bb20bdc1cd8ddc85930bcc6ec82ef1bb60bac015868305ba0b2223ec00f094239f221dc7210cc61b5216ccdd5001e07848528155031237741ac83d107522652008c1eb00aa03ac39c87c3001200443e782f705e2375c6ed89531b1a0b648c243f787be03f46ea432b83d6001c00181550ece46143e682d98c1a20ec135c6291bc1032e17c80ca84cf0a247dc426385fe3f8a035c78b1f661f3439c8429000e01aa0ddd1851bad03e60b88dd5207e03e46ed8d0f1e7103e602d8deb01de05c46ea907f1d8101ee03d80f91bd6007c3b0913c81f301ec1fa8de307da377c00f8029095205c46ea805b001e06ec6f28485125a03ac24789c504c644ec856860d04ce03e480b8f23203e01dc6eb82eb1bb20a146cd426780b6376c14a83dd155e37740388f4484c737940b88dd51bce16f42eb8c4c837701ec1f683f5037603ec00f807502e206320ddc48908f901eea32807b01cb18a46eb407ba8ca01ec30c8dea80f7098c03d8de5095205c46ea800f01de03940dd82eb05de3c8c6ed41bba8ca183425484350a1637440f082331bba03ac6cd8be51bb206ec6e9426382e2375425484351ba2078428594650c1a02dc9148deb01ca0d7c832423386c248ec8f140e5851616da03dc1711baa12a421a8dd103c2142ca32860d00b6003c07d92291a1e37ac6ee80ef06c2035c0ad83050eca37647d688e280af48a46f5400f801e379402b84932085015e03d8dd500ae36341f185b680af01ec6ea800f1bca03ac1198dd700ae01fc00080091ba607dc6e88ddd02d23ebc8514057801e379407580e50466375c0ee80571bd60a4480d82f71bba07dc1338dd11ba6098603687390eba418a02bc07b1baa003c6f280eb00ae37841198dd701a618642d68ddf04c20bdc17982ef1bba37646ed81fb04ce1a946f48fb1125a16ec8034261801e379407580e50466375c0ee901c80f7003c6f280eb0466375c0ee807b03e636346e892d91bb903ae07380eb24e5039630680e51b1a05c46ea80571bc2003c6f282331bae034c05f84370876447c00f83ed07ee142c6f1848500ea020c8aa815f1ba235c46ee81f703f6374c2ba8de90aba312a072c60d00ae37841198dd703ba034c0728437223e0fb46f18ddf010600e4146900a81cb08cc6eb82f704c609846ee826720b6217202bcdd1001e379424882331bae077402b8dd501d603942898de903f607e46ee8dd3228e0bdc1b0807f1986057c0b48d8d017e3c12072c00f1bca015c6ea80eb092203946ee81f71ba609ac0b58be484d708cc6eb82ef1bb6003c6f280571baa12440758be904d503960078de500ae375424880eb17d2039202bc00f1bca12441198dd700f607c40fa81f31b1a374c6f48ddd01ce144c42a400f80ae376c007826b9e763632072c5471b19015e00787851b19003e1198dd701ca37740fb82671ba2374c0078f5320c5003e0078deb01ca37740fd8de903ee07cc6ea80e30656378416c8dd300fe08cc6eb805703ba09ac05c42d9892e0b646f1426b8466375c06882f305de09aa195c0e51bba07dc6e9807f03e6375407181fb1bd23744133800f1bd608cc6eb81dd01a2126428991f928c6376c17980cb1bb103960728dd085b30fd491440e59c0a08cc6eb836105ee07740728fb51baa038c3d840e58466375c3b28fad051a08cc6eb8361001e37ac0ee80d1202a408c072826b9bb2376c065c2dd0655003e1198dd70522003c0718dd503e207cc6e88dd31bba0d847028fb51fee3d4c0028fd0801f003c1198dd7052207740658de10c2229d417b8ddd04ce416c90440cb9c0a032a133c1f3047338246ea40cb8472378c04182331bae0a441338de9001e077406980cb018a09ac6f382d91f6201946ef8033000a41a41f68f2f0df61464306861f0daa216c5fc834905e6376c8b08dd885b3020c1198dd70e721cf43ae81ef1bba07dc6e890631ba509ae1198dd70522099c6f4806d0e721cf43ae81ef1bba07dc6e88dd30a1e451c836423987ea08cc6eb829104ce18bc06980d1223e3d2c7ab860d04d6377c01c80690e723ecc3c08dd90cca3d648b984e1035e08e4167426b9e96447c23d93a5268646f42f682d8801f08cc6eb8291015e099c6f484991bc2003c39c84971bc60fd4036806922a600cc01c8ddf1e9611ec80c93a484cf08cc6eb81dd03f607d46e88fe91bb9003e7d9875d016e08cc6eb8bc50c1a099c135800f1ba20d846ee81f303f637546f48847092e142c71d4bc58eba02bc1198dd703ba387c6ee8bc51bd207d46e88fe9a4ce375270fc1f303ee07ec6ea8dd1228e37a442384970a164dd46f14bc5892e4512119cbc5046637540b891d6846708cc7f4817d178b489c3ae8bc51bba4a3470f52d781a602fc266528d86ba3ed2074c0e901ca)) (q (ReplayFast.packedGroup 6 0x453c6c6883f1ba9066e6ed817d1bba03a46e881e500fe002c6f080ad020a0084012800f1fb6142c28985111bd2379c2568f45209e1c8c728917702061d44355417d84da03a40ab8dd71ba2079403f800b1bc20154056802b001e0adc3a788550786066c3b487d10a16144c2888dd9071a37a46f3817d059e19643328de307d6112c2ad85ab0b92389215bc00b1bc237440108025001e123424880d71bca03ec8a78d8d23fe3752136c0e902ae375c0ca84ef1ba207940058de1015a0414016800f01aa0c2c1828ddd1bb20d841c782b70786067c24c84950922156c6f48de31bca119c34285b31fc213947ef4263a0d609b20abc021004a003c0ab815981b203ac0748de504c6376a0abc07f1ba207940568055032a055c0ac80b91ea613bc0058de1020a00ac184828306b20d1c8288de9095a1a940b6c72306d505660058de1004200940078499092237a46f28309134e40ac6dd4157832a002c6f08021004a00ac0078159060e16dc0b68ddb02ae09f41ac8347022e13a427283e1091a126406b8de90e464fc21f0cdd103ca01fc056810519863f1c0b5927282af0f846f28159060e16dc6e881e500fe002c6f08055015a04140108025001e186c25089a71bd6035c6ea866301f61ce46c6875d0f9e05a424c81570e4637a21f0c27502b20c1c2db860d1ba2079403f800b1bc2015405684910eae1f3421690311bd105b67ce807f1ba207940568159060e16dc02a800b1bc205b46f2849101723d4c082800f06b21d346d18cc320a214446ea815f1bd2379c07e85c90441066e0058de11ba201fc0f28105015a3f6c2888de70a2637a4661815f00aa1d3c3b483e1033637540de8fd88787002c6f08dd100fe079408280ad1fb614446f385131bd2330c0af80550e9e1da484081bd07c23f646ea41599bba002c6f08021004a003c1848159091a124406b8de5229e04046ea8f391bb5056600583090b6e18346e881e500fe378402a80ad020a1d543ab80b90f661f347a9835d20a237a4256842907d6378c0ac87150d4905666e083c31bb20e34332928e81cb1b3c08b400b82b203946e8835f001510d61468dd682b300b40ac843685f31a5c8274273807203ac47b84b51bc611a4472415d874637620acc00b06b2374401580d505060d7c6eb400b801612a46f48dd1091a07b424e8de501d6041405684a31bc6020c661815f0186006c03a8a2a80173744056802d0036003c21a84370a1618340058de502b236340b885bb01f6375403b807503c20a14139815f20ca375a0acc2f91bb600b421a850b086e374408281590a3637a40f6815d1ea605bc074860d015a18720acc2f91bb603a401684370c1a10d42728f57015a14a48a981591ea6187639f8bfb1bae1874a378dea85f3002c6f2816d80420094007807b8202098a005c02d086e183421a8dd1015a03ac0058de90a36379c03d8d8d0ec205648a98ddb0eca3d4c17c8fad0e7e375c033800504d901ee0b8807b02da37523b0c02d086a002c6f4851b015a05643b28f5322a63eb439f843904ce375a005c0eb005a10dc306843509ca142c6e880ad020a07b42498fdb00fe002c6e98dd702260b2221cc0e91f6251bc6ef90db1bd50be6012802b001e0be417d9017109a10e46f245198a3201a2133c28904ce1466002826482b33744082850b0a36454c0ac42f99ba20414016851905f60bf417c8dd71bba376421a84370a161834447876311c514666e880ad020a0084012800f01ae3c8c06c80fd1b1a37540b481e102aa330c7a980010e7e019a21cc48f1bc618a421c85188ea70c243148721850610f41ac850b127d0ade3b787950ed63f741138361056e0c44132462b851a36320bec48d020a00ac25584ad094e37846f48de30aba252c1f5817c8517003c14582911bb63c8c6c6461f8ade119a2dbc021004a003c06c80eb01ae12846f242d9a29e04046dd42c98c4618ac36a417d88960e3481040ad9ba200941758021001e05f401582c90c3e0a0c33f80d70c3637ac335867d04fa16dc6f080b3020a02b43908d8d02de055e007920b02ae37a428585110b62379c2e482d88e4305c415180fb00e237546ed8de502d61a644ea46a5801e41440aa815d1bd2142c28885b11bce172421540ad85d600ac164861f050609f4142860d0b6e378405b80ad0ece3d4c3e6873f0852001c03490b91b19198e6f2914f020203ec6ea8ddb1b1a05a4a37461f8b6e37840be82c9016e04140078359068e187c30686210cfa19fc23e943f09d237442d98de92306414230fc359059202cc05682eb020a00ac13f82851ba21d4c0b7905b02a910e6016802b229a18a43308347287e10e22dec629086d16ee010802501f640ba2dbc2c9005a18a484745478b6e05720bec2c905d60414015817d095612b42538de11bd2378c2a3828306b2374428990510b6f3d54855454782fa12ac6f084a71bc60fac2568de9059202dc082802d00360084012860d08521f143b48547071a0d244a5847d022a374a2a3c17d0d0e18342538de3095a37a42558de105d60414015800f059e376417a8ddd07b60b761ac90b11ba105f616480b7015a0bac016801b00420094015800f01ae0b741678dd905da376c79180fd1b1a375428c860d0c3618843148deb1bc23e741ac8e63178605f414c81151ba2001c7eb8dd28a331a3c192827e85bb) (q (ReplayFast.packedGroup 6 0x422a057c00f01c61ec473e82f305be3762056cdeb015a016c02e8d8d1ba2063c6eb82ab10e102b635190a9001e01ec055d4f10c9d018e17d8e291bc209fc1f3860d00ba003c30d8deb00c603bc03d8de480c703ac2488bc280270bf47b8400d977a45ba005cd8d015e02d405b800d0026003c00582ff2055004e0038027003200a404580ef1bc637ac24a8de10c32280a006c05d0fa5002e6ea8ddb1e7237546c680131bae1234007800b0e46018c2d89259001a48946f184951bc2146c6f3818b222a2dea006c00f091a1c8c2d8850b001605a40578007228e374c006838d108e0f6c7a9836306ca1cfc1498e0a80c737546c68169091a003c2e38f09218e379c0c5904f0c52189c6f084950a2227246f194b50a55004e05780b5016e1ec2006c723016a12342d892590a16156c800884680170c241858dd723fe3772003c00f004a00840168dd1001637840ab8dd302260454003848d093212542488de91bc637942b5846708be198436a871f1e5648946ea8f0906120bfc1858dd71bb6377407c91ff1b19001e0ab8dd31ba202b40828021004a003c0068de900c602e40cd84ad01ae001c6f2914f207203ec6ea8ddb1b1a05a490a4007817200346f4819b02b2018c6e880ad020a001c6ea81e102d5001e0a880b9033600346f4815900c6001c6eb800b1bc2374402a80ad004200940b881d91b1a376c82980130f961f347d6874304ce053c0364013801637840038dd7004a00840068de903b2376c0a881711b1a446c3068dd1015a015403180b902b2066c82984ad02ae374c01690ab084e378c009856b0156117a0a8c0071bae00346f48021004a0a140a88dd502e207646c682891bb5054605c819b001a37a40ac8063001637846e880ad020a006c0f08be902a23eea05cc0b900c6001c6eb8dd1015a041418583051bba37640f58361205102e607480b880c700346f4806301d2056405cc2ff1bb5018e0058de11ba214446f3850b001a37a415b8dd1000e375c1af80631bba002c6f08dd10a22379c285800d1bd202b4082817d033606942158cc280c7002c6f08dd1000e375c02a80ad020a0d840be819b1faa1d3c661873d1fba057c1318611084a37ac031851904d9018e0af80071bae374402a810500360a1412f872b00c602e2131cdd1015a01547ea8fdd1fa6001c6eb800b04c63782136cf5b1b1905f60be8081060a37620bec2ff1bb603040038dd71ba20154056810500363f546618fdd02be0c146ec9023050a0a240398d8c800f0c24003415182be02e603c8d8c800f00346f481571ba604540898dd1015a041401080250056003c0ac800708fa066c256828301ae0d647ed81eb1bba1c8c4d1826d27e102560b7806c800f3744003815102a600346f4815902ae374c08a81130016378402a80ad020a00ac23e819b095a0a0c05c8f530d4a1c8c37c836a800f00346f4815902ae374c08a81131ba202b4082802b000e36340b88dd503c211f40cd828306b2330a003c00b1bc237442888de70a1605f40068de902b202b4082802b012a001c15bc1e103d637540d28ddc84db06c41eb41a5895a1c8c8bb4095801a37a40ab8dd3005a003c04180011bc6019c252856b08be1d0c2d584690fbe16d4259400780aa330c3ab809506b21f3400382830c1a20ea0bec00d1bd205640ab8dd3001637846e88055015a04140168021004a00ac0078de52166127c6ea80d703c203ec6c6816902fa142c2888de70b8e16ac2ad856b1bc6020c1f5874f0f9e02543e887390072111c3318ddf08d242846f5417d8016378405687c682b30084012800f01b203ac06b849f1bc900360ab8dd302b200341ac802b02fa375c1838283022a044c23e400d82fa375c0ac83071ba207b40058de10a26055c6e98115022602b4082802b20a21d9c3e685b71fb60204041800d1bb2378c21783a30c1a4a3c141866706ca1b520acc021004a003c0ac8ddd001637840828dd106ba41447de817d1bae07b42898055015a3f6c7438dd90602066a0bec17d1bb637440f6800b1bc2144c0ab8dd3015a041400782ff0b6e066c7dd8fdb04da057c1ac83611baa377407e83d1034a086a0cdc1571ba600b40158081010637640cd8de284db05f46ed82ff0b6e37440f6800b1bc2144c056810502d505f66e881ed0016378428980ad020a03a40be8d8d02e23754136816b82d63eea136c02b0102020c6ec8de304da1994a57426d82ae374c1d18f3882fb03a40be419b894e199416781b108cd05f66e880ad03da1ec20abc00b1bc2374402a80ad00fe07940ab8dd70786376c0cd80e90c1a05f46f485130932518c3ab815f0f9a10bc00983e710b6377c1428289166236320bec17d1bba00941e18ddb04da008400780e9056e035c0ab8dd7001637846e8872307c212443a2914f1b1a37541ec883e87c305f46ee8723004a0f0c6ed826d0042003c07482b701ae37440f2807f032a01540568105005a006c3a7876907c20d641ed838d0692067c08b855b09ca4fc21f0c3c31bb603a41f0417d8786376c0ab8dd71ba20d840be43c382ae375c6e881e5015a009400782ff0b6e0adc79187b11b190ade6e881e500fe002c6f08055015a123425384ad0eae378c6f487cd07d6144c213419b9ba2055c6eb835f1bb609b40ab8dd7001637846e88021004a003c0be8ddd03361234248874501ae) (ReplayFast.packedGroup 6 0x374400280c1001e01a402c81e503da374c6f4806d0e723ecc818872306b20f5c811815c80db001406c80af00da363202cc15900b20012034cdd1000a03640578d8d010201fc0588dd91ba6484c35440679ba2001407e8dd503c2016606c80af1b1a014c83a40019ba2001406c80af1b1a014c6ee81eb0002376c07e8dd502d201646eb8361202a0a440558dea80b300046ed80591f39000602c80af1b1a000414480690452375a000c00501b202bc6c680531ba237740f580011faa3f743e7873900ce375c1b0826680cf01646e88ddd03d602bc6c68053000a036400087cf0e7200246ef80670066020e1148005018202f405d80af1b1a001c141827d0c1a00c4a4083ed1bc60a846f0872f1bd5019e6e88ddd03d602bc6c68053000a03640008fc8801302bc6c6803900cd000602c8ddd1ba2001405e80af1b1a001c0408083000200246ec8de3045646ac6ef806900ce1ce43ae816f214901a600280c1015e3634142828904fa375a033c00501b202bc6c680ad00ca453c11c40599bba001405e800700d2375c02c8081010637646f1823100ce46ac6ef406780b2002400083591ba207ac00280d9015e36340748ddb01fa37540b4918700cd03a602c80091ba207ac00280e9229e3892074c3591ba202bc6c680e90eba05bc0aa40e9815e363439c8293015901666e881eb015e36341ac80591f8e376a065c2291c1902ae05587cf19861ce40018066815700146e880d9015e363404080091bb2055491c8f531bbe1cfc7d8406984ba0d9a02cc3f7000b00146f0805900d212a462e4069800a37840578d8d01f2375c02c8dd103d63774007805f2292376403487391f66425a034c0cb015637940028de1015e363403480f91bae0a240568f36819702bc6c6806901f2375c14480ab1bca003c0028de100be05446ee91491bb2032c30687811f661ce40568ddf00b237440f281ed1ba637a4043851b01ae01443c340cb82a2377402c80ab1bca00146f080af1b1a01a407c8dd71ba207b46f485ad019502b601c87c8815702b40028de100be01a407c8dd705de02bc6c6828901d2014c007849d00d603bc06b83051bb202040b88fd51b361cf430690af015505c60028de100be1274007806b01de035c18587da82a707846ea4005800a02b605a8058800b03e46eb80051bca02b403482ef015e363414480e90e5102b6308806a80b301a407c8dd7015e02b2002c42300d203e46eb82ef015e363414480e9001e016424881711bb2022418280d71ba205f443680530f9e3f5480590530e723f74002806d02a609920bec1eb033637720b8c0f900d2108c02c81711bba05f46e8819b8616003c0f281e11ba63754043920501ad05f607c8dd7044e020424880af1b1a01a4177828901d2014c3e78fd520a61ce47ee806d04ca054c6e8417181f2375c1138081092202bc6c6806905de0a240748053057a3f547ee826506c2374207cc0f9060e37740a8c3dd00d103e607c8de500ba01ac00780ef1fc503e602e8069015e363400781711bd603bc14b80d702fa12ac6f080f9095a129c1418de91bc60d646168dd10a26151c855800302a105f66f5826b0c1a12340578d8d00d21a64074800f095a129c6f48de3201e3f4c3e687dd0e8612dc3c4946f0b6a37540af822082e3186c8bd406980d2376a0b5cfdd11c50566057862a80d301a46f582ab00d23ff46f5415780be035c014843680d301a430681bb00d203bc00786111bc20bfc9d9406980d22444034805f00ba18bc36688d500d201746eb92631ba105463e687430f9103ae7c7827e80f70e8c8b0406981de02bc6c6800f00f60bfc6f280d701d6123425584a7095a37846f18de9201e020c3e58fd31f5a01a40a891851bae07bc3c08d091bb905460578d8d052206ea034c00f01de01ec6f280af1b1a129c6f184ab1bc2403c3e687430f963eb47e98083095a37a424680eb05fe1a1c0a88dd702ae038c034415780060b747ce4151815e363400781ef04d20f646ee414f80ee44fc48940af9e7644f202ccde11bae0bbc02c80eb091a129c2568de31bd2020c1f580ae81f3129c6f184ad1bd20fac041805901d612341188dd905da02be6168fd51fa61fc42134061a30a44ec6f384a91bb602bc21e850b0a4237448a984390e721d0c3ae87df01f20a1418482830e420d646e9815b016a07ac6ee806105f237ac13990db1bbd03e6140827f06b20c1c0ad81eb1bb902be01780af050a4dea057c3ed1bbe00e41fa8de3095203ac0348309015d038e14c8deb0c364612030c0610a6205fc383818f13ad032e6ef803905120be447b9144815f1ce43df848f0b5a377c8aa803911ee0fa422486971e8d02ae7978dde80d701ac6f584af0156453c6dd40ab9bb61a8c250800f015e2f7c07180d7011237640658dd70c3602ac34740e380b636340c7915310e9032e1438de701d2038c7d9873907c637540b880ca81c7368481140cb9b1a05fc03640b987da48a2057c6a3094213346ed85cd178102b65fb8d8c80d737ac35184a1020202b4306903f0c3618646c68dd71bc2132c266806b1bce171c2e68de91baa078c057406b851a05fc05c8ddf08f6378c24a806b0f02032c6ec40b9a4b63742056c00f1bd6128408082ff01c6375c35180ad099a171c2e68de91baa078c05c8d8d015f02bc6e840e3854a47da05ccf23055e)))) (q (q (ReplayFast.packedGroup 6 0xb3e41c86bb0bf90b060889308857b164c2ea849d0a590ade09f850309ba137c9e842af8cba1eac1c942ab867a528c9ef42a5966a152ca5284d90592492214bd2990f050a468778f8a85172b0c3208c9c850713a42738f2082fb1bec0be4281a84a3002139c57b22fa1582136cbdb06e62dca11ac5f3002208d4018426b8b225172134c02f04cf0c1416342658a7e2a0a131c5f500c50986015801b04ad097e0218078847312c434d423189b21374473422186864b6a0f7c67120ed078e20285fc8377104428341a589b24404a528501027a04c42198b35219d066e40a85fe82ff1adc35990f482fb09d4787852b249210cc0b98b3482f70cf487d854d075253941eb4173809a010c0c7416f87520f5a07cc33d249103a637080e91a3e1b8407c8b1482a70cf42f2947281f31b843718d2d0dce2fc44a886e519ee253c36f815d15ba0e2c19e854d01f2492410c82790c4206349cf812f02a5057619e8f0c82a704ec01840f9867a153492490fb0c523d1429640e981f2054c33980e902ba05cc18b8b27075e05ba0b9c6b302e31b5c419416f86fe2e620aec6e7179e1a24343815d0b2a3fe41e78905120e035c1c489cb0a9a51c20aec6e518d5056618b88c90f761a720a9c6e318fd03e607c86e50dc61b9c35c86d70c5e03bc0a980e90ce619ec33c8beb1a2e251c6788d270b2a3fe49a783b7079e30ac06b84c51c022ca419186aa82a703e463d86430c7a1b9436b815902a6165463541598dce2f3a0a9c6df0e4a0edc35c934f1902302463e8ab5048e38045844151824243d207cc6e30d661b5c33e866d1a52203c41780f90e0a1a7207cc6e3062e2ca41d7837f173903a60508d1a81c700b400f814281b704840918a428197032c533811f16fd032e0908123148102f65058cd4816f022c2529164816b33c42be8d168167141c2aa40b18d961b4c1b540af9ab6357497240ad8c62176c41840ab8cf2284406b409580ba032a041c73901b501fe26c94b680f7023c788406d8a6a4d22035c5570a0501a6160866880cf00c42fa82c500c7115c334406189060166244805781ea028a029c70f00731b6ca07403399ea1c5a008c6d10d920da2007d22102e605fc0bd400d861645a2005c99b077e26b2004c1f72961001e17f86a70659001691f905f248232b2001c68b0d26129c3344001800e0d640078dd71f3a001c1ac800f1bae002c6e880af1b1a00246ea8169000202dc00280d91bb6040c17680031bb237840358ef91d3618346f18f810cca3652003c00f1bae37440578d8d001237540b48001000a036400380111bb6040c17682f11bb23774035823128de003439c900d1ba500460078dd7000a02f405d80af1b1a001c8c280111bba3e74114829d0c4e0d8c0294011800a04046f2800f1bae002c6e880af1b1a00246ea8169000202dc05980d90656019439c80111f7d003e00082ef05ee0bcc6ed8ddd1bb2003c03d8dd2801f3744002800b015e36340048dd502d20364130400b815e363421a8001015e36340058ddd05e2038c6ed40098002001407e8ddb05de0bc46eb8ddd0012002e00780388013000400280fd1bb60bc46ee82ed1bb20bbc6eb80b7016637440578d8d0006378400487391eea142c3f785131bce06946f44009800a02bc6c68dd101b20252001c00105e237741768dd905de375c05b80b31ba2001406c80c3017602bc6c680070c523c1c1b18365276205bc2858e0b1eea1ce2000cdd1000a03640578d8d000202d4004800300c2453a004c0631bb602bc6c682890066375a001c001015e018c00281030012378c6ea80591bc237446c680571bae000c39c875d1f663d2c88f850b0c1a3dac42340099ba202bc24b800a8007375402b8dd71ba202bc6c6816900c600140818ddb000201646f080d900ca00240018ddf1e5e48b4306850b17f63d4c423405780ae000402c9242806700cc0004063800202d46e8800501b202bc6c681011bca018603087d280af000402c8de1016a374400280d90186030405d80af1b1a0d640318dd700ce123c6f183f500d203f46ea81690d520a2c02b406980020d640318dd700ce124c6f484af00b2378405a8dd1000a036405e80af1b1a376c0818289183e1aa428d915280cf374400280af1b1a37948a781011baa20fc6ed4063800a018416c8de480c301646f080af1b1a124c6f4862900c101666e88005015e124424c8de5229e002e0058de8806708a400280c1015e3634142827f0066376c14b918a806700140808de5092209aa007c005018208a4142827f0dfa02f405d80af1b1a001c1b18e0d0526377c0318dda8003001405e80bb015e36340038001001e375c019828500720d8c1b282931bb608a4029c0cb00c6377a01cc2851f3d00ce6e880af1b1a05bc6e8803302a600cc03687390f8637440f68de90002003c6eb803906c60d940298de1000a453c6e880bd0176001c0658ddf07ce41e42138de70a160692029c005229e37440f68de903ca374c0578d8d00c23c041644039800a453c0ff803300da1d0c3ef8741100637440f68001001e375c02c80671bb603046ab8d591f3e1a34150860d1bd61a6425b8645239500ce000800f1bae01640338ddb1ba2001406c80af1b1a014c7d18033000600e46618ddf06b2020a02cc007010201fc6ec8dd304620032007c0af1b1a37440b781590002) (ReplayFast.packedGroup 6 0x4ac43f7837f1752292c5af8b8b040e1c449c646ad823e22aa322c35d07560ecc3f783af261a0eac1d783b302261e0c270856f06ba1fbc2a588c50c8a53221aec4e1022615bc2bb8783075621fc1d786b10f4e0d7429888c5222a14041f786ad02620702356c6ad0ddb2d741be89c08d5b2dcc1de870b0dba4e22322d11509c2140402783ef10fe2cd4a4885a10fde04c491787d086bb1e9c38584e10ade15dc3c183ab07660ebc1ae83bd0c8a1ab428083ef0f2e203c42c87cf10121bb437487b317362fcc3828d3a8f6729343828a7c8d5b13842b78577077a19142a587968c8b1ab436e8f79174e191452447978e161e5c9f18ba68f2f203c40491cb17361e5a3d3c4e10ade0eac1d78577182a4ac438583bd27111ac61bf84e1022615bc2bb83ab075e539c5a9411387560ecc3f783af032a044c2bb92330d621b5c3d3870b101e2024431851f06fe1ecc51d8b9b0a6214fc88a8b548f4f0ecc1d587ef075e1e9c9598b5e8f4f1ac436b83ab07661fbc388880f1012044c9198577075e1e9c5d48a4b173614c429f911517151e9e1bf86b187660eac08992330aee06543f783af0d622a1c6a08bb9188a081c36e87112396215c2988779222a071c67746b187560ecc08985a1036600842bb81950fde138443f83af0e161ac45ae835d06e60dec1be8531178e2aac4e0817d10d91ac61de851f0d5a1ac47bc87a72925147e1de870b10a221643d286b9292512361db836a86bb30cc5298b5d040e234a119d4992925044e270823307660eac8f587050ada14bc1fa805f0a5214c421f87ef10fe0ebc28f90f11882200c36888a302262cd41ae81f7013e35ec1b38275091a2a6448284af11c647748a582071461238e6bd88e2920b46ac24548e386f60e1c9548a488f771eec1b3451f89c215b41d983ab268617b428f88a303ee18a41b3423389c215b41d5852f0a520ebc47181ad04664d0c8f585ed0a3e3d341a648f7a0ba1d62119c233075e0dfc13646af87725032119c4e121e20ebc5b7856d087e0eac1d987ef075e5324547824723ba1eac35741eb83d608ca472d32516e51f7e1d7933d132a1f7c54748e389c20eac1d988a30a5e18948f547ef8b3e495c37b87250f7e1fba469c6dd2395223e71c81611cc121d64518f6f036521c610391ca90db228c3e8485d936221741c48a4890bb0df44d8485b8086062242acd3b25ba3502429c6d10fa1213625f86aa8f7f13842cf87bf0ada129c7f8910a906321344188b3a909b0dfca164123909a29440918970909b049c08f89b890770dfc5e34527a13e162c293483386e620c61bc8b5c899f081c267480385920db23f8d0e7251e0d9a3f7c1f705bd1f7e1d983ab0ec60ebc11d87ce8fbb4f64a0447db967e2f823e9c3b3075e0944a2247d186da0daca6e80ea8f9f138443f91af118a1dba3e5cd3f040e2a123e4c97304122962293c4e10a4d1f1e994849e8f8b513410f47c3875e509a3e0d1b306a51efe270859f24ae1bdc392932b0f7707dc45147b396b2367c5d447b18bce445c89047ab93ba27c23cacb6b06fe326a3c8d2950f1743343c24789a936162c0e74787832a43e23c2c3bd1eb91e0694f8a788efb044c0dc476f826204f401841df843e062206ec1df01b9156e07f855a8ed71bac469476388a653d23b0c08129651ce636787388123079c04840e98b6a03a23abc6290f21001e08080068eab1c8c92e422f845e4faa3a8c54b2949059e37d92f8820f059c083474f89b252523a6c0f521751d1619e93a28e871c2c9cd471d9b621c723a0c6dd20891cf61a3836c8e73139c3e0472f8dc22a92395c6ff1a191ca62178d128e4316945a14705868a3c6a366cc6b190e15f463d46a98cd212ac93746a7a6024cda0e0c04d1f09037606e81c085f70bec8b346a583ca512a2b5c56b1e911a6e3659260896f176c3198535096d1a6638890448ccf101429f91128ccb04fc8d746638c66327a32dc5bf1f26157a23fc6e308fd078e2ed83a30c624bec0f14645a2562e6a203c5db0bc6101a315c633150512de25b8fb68c4f2a0c38486bb0fe5187636d90f48c231b5c95245cd8a9e3dea2e1c19927e5054636d8150884f153c21345bba246364c87045b7842a174a2d8c1f7036d156e250800c8a8f00347fc442789b2109c280451ba67e146610889a48a2341645ff44b7a5f617f225acae1070e34f2259c4db06a2415224fd4710996173a24dc357028d126618b86371f324b720e3c127038d125620e804b090d1236963837f1539112e37d852a829f127407d805b05f60a8c8608925029e2d0400c86fb22d642cc05885288893023c2e144478df20db221ec6d90db6317a023c457298213a40a2804f008e479221ccccf0a8627f221ac669060a1a4a217c42f0a7a150c62c442f938e14d44e4442d83b21aaa215c5cd1f4d10a685e9254884f3cc42e74425866e0d4a075c36b06da0c1c07543f7833208041dc8f8b219a50321f5cf8b0ee64d021f4c4430ff2196a1f3c33d28e50f862cf927e87b73e5c0b98b35294d0f662cf84e121e10f4629991308787018c36790fe874714cc9a4438d877a1c6a1c5d03d0cd10d8e8e28c6486bb0944a48432b9f12218c3c987f527ae0e52191c0c126e10c065b58b61080a2d8a17ccab9248a2ac217bc04b20dd0bbe37a872485bf411c39242dd8936117a16cc2b5263d)) (q (ReplayFast.packedGroup 6 0x12742a380ef24523ba2082d15102be044c28583af132214b424e91e902ca042c73981e90aba125c08787ff10021da43b08dad030238840828749249237b418390be8217142c0af91510a5a12748f4816505da3d0421f866902260ecc1d782d103ca1a943af87670f1e1ed4087810b033a2f9406f82e91c31067622282bb0ab60664446410b8d4a1d7c3b481e5021606742ad8019004a24c4466814b024e395a0b2cec71cca04de0f4855d092e47f435241238016153404188b522a251c40af85b50226142c1ee8edb03d239b429686a501ee1d9c76c87b5021f157424b8584820b39cc2ae86a681fb08ec122803081ef3f0c1fa8f590d02424a048c1c30121020e2e585930b2a165c027800b0a9a020a065cf6111f9020e1d983af031a064402d804101f6052c012802d021e035c05383ab07a60ebc0418a8e814f1bfc7d5894881070c6c4ff404f8016044c1d983af0756153484884270b9646f49198597026229bc26c815f0a1606447ca8285009e397473f81e10196148c797860d01063a0c0f5835f1d1a029c83240cb8ea20f4c03ec3df1d19013e2a69091237a109c53785cb03223e543a68597026213640af804f1c0637b403e875107a60f7c70a407d850a142c2918f2f0c1a020c70381eb20ce029c70a404f8a9a42447ca8285237a016c79284270b96165c0988a6f09b2057c2da850b00fa148c797860d0106032c027836702fa037606383d681971a943b28fbd1f5a1dfc06e8e9d06b6419c75480a785d60f5a041cf8f059209d41a6407d8a9a109c2e58a6f02be16d42858751009e1a943b38fbd0f9a1dfc06e8eb121563aba027c3d31cda0f7c72f400b801646f41d983af0e9e050c08786b1009e1c540898083014a029c03e84d9113a185c225407d8b9e164c84885ad00f9029e1d983af02261ac400591bd2392020c191804f0e2a1d3c0a180a50b9e164c012810f09b210b4349844b0c4a1a4a052cf2b0f55020e8de874f0286043c84884d90bae01f43128f2e80fb04dc105403581962784093899e80170eac0058597009e1c5401a805586160f5a01ac3ab02260ecc0058597036e164c1d78147009e1c5437d86b10a160b4405285d70436036407b80f101fa463403e8e2b1c4239146d3800100aa00d471e8361051224fc3ae808280fb0ef40828123132d01567158e211c8a39546d3800103ce01541788035014e394c0b2807d106a12443a38e4f1f7a14841fa875282cb11a4238874b1c99029e236848e814b0eac08983b3036e0ebc0a38f2b05d22552005c3af0766051c37d86b106ba17443d981f300160ba48c6400b87561ac4027835d076617443d980d303e60ebc08986fb014a3d044c8852d0e2a002c37f8371273e16f2052c147014a39740b28e2a814b17443d9852d03e607742e781470a1602940cc80cb077a3922052c1051c923884052810b033e0efc0534105823e04845aa40a59cae38842ae8e531b223ccc7ac8455014a3904a7b82f50c1a18a48138e3c80cb089c7f5404f8df61ac42da81130a160ecc1d783ab052e013c1ae85cf0ba21ecc0ee81f30b4e2644032811f0f56051c7158e491c42395c95983b9033224fc8fd858680cb281c4e181991d1a43ec4d6404f852e1bec35881130a160ecc1d783ab0b2e16540db85630bae1f3c3dd8201140e06640279091028e1ab4715404f840a3c9c3a68db512aa37e401a804f0286041472e88471ea61cfc1bd80648f771f3c35885630756044c1d98597036e165414b86fb0f7639fa3e7c3ab0b2a1f3c14b456382260eac2ca83b30b2e0a5c37d86b1043603f42b187cf86fa270a247c48f00f9158e2cb859506460f5c0db85631d1a1eee0cc93ba8ac74eec0cc83f787ba3a2214bc6fb0d62044c28583b3075e0eac14b85770b2e16542c981b7174623744d58b5f11b62364100821703322e2c73f874f237a0c8c2e5821b028604648b383d71d2a036408283f71f1639747448e8d0ee20bc41dd8f731fb6123c2b142978df61ac408983b3075e0eac1ae85d10f6607fc0f985a713223d045d189ab16be085c0cc8b8b1d1a47cc14b47b3a8e2086c2e847ab89b23cc42804789a136156c8c8478383fe5362358c3b3075e217435883af0a92044c1d983ab0f121e0a3d3ce3710851e5e1c48ba08f130df43c4837f0c891e26949837f140a27048d8833703321f843d294928d63152408983af07561bec3c18789024e0dfc3cb86f70b2a1c941db837d140a1ac44e04797944e31145d98d348f130df494947838f062e241c4899c8f074ac43c1812113311e0e3c487830e220e248ca899e8f13494c5ae478397422ecc4d446fb87660ebc42e46b1a3620cdc0cc91cf0fc10d761d99471255e1742089c3b30756044ca4d858b09c20ebc1ae854d132a0e6437f910b23d6200c13a87ba8c8b1914a688121023e2e22322c9eb12ee049c4d4435d8756044c1d9949b0b16427c27085290f12173c2e891510a5a1bec7e083f506463ca40c7429796a22d7a089c35d09da0eac1d981130dfe13841d789950a9646bc2808297027a0fbc3ef83af151e091c20d435d82261bfc37d86df07560ecc3f783af256253243858a8f101e218c38c83af25620eaca64870b101e210ca1288ad136a4d7412387aa82270eac1d987ef09c20ebc089856f0aee0d7432292b10d622a1c6a08c45040e1c4497a91ca8d63) (q (ReplayFast.packedGroup 6 0xd40ce85950b2e043c1d583d702ae01742eb4157898a055a0cec5cf0a52138c849410f893a0f5202ec00b0a6202e41d78ff9016243eca6f895b066615dc2cb859302ae447ca2182190cd20acca0f81e0806b002c298803500ba4244213875107da164c21b803500ba109c2c98751001614c484883ed237a04c437f8e9f14de1d3c26c87050062520404480c720f903de13a8f950321017601a81050dfe002c298805d0b2a1c9484d9191079a51c48a8895b0a5a3d04a458fc30cd21d5c34d40659d6e3a2c7348ebf05e6019202ec0f7023200d408280b9001614c408983b3075e0eac02e810f077a06742bb818d03fe07941f287b90f6e1e4c7818d9f1ef21ae4374949302ca29244488a7d06f605f451941e5875e0ecc08980b901ee043c0ce857703ca07a41028a9f024e509a102c3bd06fe0e1c0278a9683d328a40f441e5833a002c298803501ee04641d783b3022602e40878577031a07943888205052e29ac2788f51048e29ea14bc37f147908161de820506fe013c5b34205a562059428f41e994660c645424165833205920cec3ab006a002c298810512b607741eb886882cb33440938ba0821f0eac01a800b0a62041402e83af0dfe059428e814f0da61b444c8852b0b26035c0ce83f508661aa434540f7875600d40058531020a03dc2ca805d07660ebc08781d903d203dc2ca83af0a3a00d410c83ab001614c4082859500ba164c0a781e50409043e07b8595006a0414087423380ba07620f4c3ab006a002c298810501ee165402e83b3075e07a40ec42279bee22420ecc1d9004a0d1c0a741e981720ef41d58035001614c408280f70b2a01742c98219021e07940f4818f0dfe0eac369852b040a00a406383d706ce0a9c72542058dfe1b4c29586d1031e0ecc1d5805d022606dc0af80d7033a007c1fa86a900ee1fc41428271055a38b47218e23202238fa0f2c03504320eac0058531020a165402e85930c5e03bc06b814f02461b440ce83ed0866182c00240f78756044c1d98035020a06dc0058531075e173ca3885d122a2256c29689911e82127407b81e503d307a40a741eb97423e2c52441e9818e0f5c87d41e589ca057c37f83590e4a0f342a39149217e0064077866902961a3c3ab80010c323c3c03b8e2d1b52388c19788a11f4900d6005853107660ebc01a81e903c316549864035875e0ecc089800b017207841de81e50c8a07ac2bb885d006a0cac0cc803483d70ecc005853103d1079605c83af0766044c00581e10a6207942bb81e98ba21ecc0f3c1f310d107961de81e903ca07ac2a181e7147d07965d08a49135208040f241e986fe0df44f58977140a066426a8b210f09078637f853109b246f408c85290aee07840f486dd06fe0df450289770332147a0f4c3bd03d226a40f5c96f009e267a0f4c85d03cf08043cb81e5877a06647c587711e061e9411941e194de4c32072c6d101c9048e37f81e08173002c29883b3075e0eac0918143020a02e40f280170042016c27c41e5801614c41d583af028605941d98123020a02e40a789910b2a164c06b810f031e067400f807704e23d141b341d9831a0644020814a82cb08642eb80fb0321053e87d9249060e1e241eb40b98dfe13643a791bd14de424474f8131017248bc4294143a4a61bb205cd43323e6050c05c8b34819b51948ba40b987da1d4203ec5e5081a50740e0404f83320caa005c3ab00161534082804f213601f402e80b880bf049c3fb405d8dfe017402f80cd0a560f5c3699206817302e400581050a9a013c2e785d72136164c10c807d0756044c1d981b7029e043c0c781d902c9078629581dd81620c1c34d41d9833a007c03b8271033f0c2c1b3419d82e6029a0b2c6ff043215341eb80d701620d9c044802901de2ed41539438829f1bfc10c854d0e9e424474f875107da029c1eb80d706ce022407790db287102e6005807d0a9a013c2eb82190b9e164c84d8105075e0eac05c8b33021e1d3c848875107da029c06b812391860dfc47d40a7818e2cd4053410f87560ecc1d7810f07ae0c1c924834724a9043e1d983af29be50cc92a40b9801601f408983ab0a9a013c84d85d70432173c2c983b3020a06dc1d791bd0172015408788ef02462d7409bc1271841048e5488b3306ce09c406b410f94a60dfc51d40b982be142c7158e211caa1a947a9805502be142c72480b91b4e016c1b383dd1c8a0bec1518a9111f502e639f8bfd29d2393c726805f0172396407781d9205a391203ec11307660ebc1d586a700fa20c40cc929082172d2451c408390762cea03ec00b0a9a0eac082904702260ecc0db8e8d05ca0fda027c3ab02260ecc0058105036e0ebc02780830216153403e810f208e3fe474694c9284a0ef41df837f167501f62a691991cfe3fcc03e410fa106454429689911e8221a424e9249286645ac0a788928217020c1d581130766002c08281b70a9a057c2da850b1d12042c1ac8e5d07ba0f8c7468e7f0432420c8a88e970a5a26440f6924901ee056c1838e930ece0f5c24b87b51bf9042e005854d020a020c1d58113076606dc74483dd208e3a32082c54d29c9020e082800b0a9a020c45a915128e2057c2da81130a1614b407b82e51da63b4409b8e66820b002c2a68083116a45442e89471009e16d408983ab024626442968f41020a03dc823939f00aa) (ReplayFast.packedGroup 6 0x46a2005c00b002e044c03e8035075603646198d1d03320df490e8a0f0dfe372c66c935f024e052c3d487ad0fca1de43fd84f721aa430c200846f011a10fc2448cb8829706647ae8785076e0f7c6a087251f1615dc9ca877081b3044c00b8c85002e0eac06c8199182903661d58113002e01f410380d9024e071c3ba87e50ee23dcc3d2837302960edc0ab828102b646c49c285310aee21a20adcc2f0f2234d20abc3ab0226005c03e820701b2071c3b88f730f4a052c1db86f70e4a15dc9c28c8482973d7460a40d9840e005c089807d0dba0ebc1d5814b02ae3344610870f03320df499e80d920ba3d7206cc3ab0766044c00b89eb021e1bfc1ac8c21127624e4142850b076e0f741dd944f06ce33bc13885a70e4a12b406b80d9063e01c473c8e5b1b6603c40ad8df51ea646b20abc01700fa4d4c00b807d006a372c9ab414b806a0ebc0a583991b962a3a0a5c0170f8504de08780e4823f1c3c3888b5682171b6446b40db8db225d203ec3af002e2dca01ac3af002e00d45b9405389aa0664388805321ea16e414840358016005c64880170226321405c820700fa1c4401a86dd052101f600b83ab182900d636e80170766044c05c83af0756046409380db00fa059419b8711002e0ebc01a942704ea0d9c1db908c81b702e400580170232049c08f80db040e1b741d981130c1a0ebc1d582d109b246bc10e8a0513821c3c19b8199132a0dec1cc810f048e09d41708a171cea39dc15c85dd1171036e66c91af141d02e61d9801714c1029626c870500c9005e1bf801680cb13648d7854b0ea21dbc1f685008043227c60b4017871202e40058113075e019436b83ab002e265c4cf89a10e22008200bc0b90016044c1d783b300ca1b5c1d58017014a23c446788c3119a00861038290802f005c010805b044606240c8854b029502961d783ab16a60ebc68c80a502260ebc5b3800b075e49e405c80650332036c8d88b6281b70ebc3f4877b252a2da205cc3af076628f2052c4d9235e04f43a890eb0a9612a428083ed054a10da032c00b07660ebc1bf80b924f228f400583af06fe01941038b6880cb044c1d7837f00ca02940cc8b66814b044c1d7837f16ce02e41bf83af16c60dfc00583af16d2036c26a8157026e002c1d783b306fe07941398577014a078410f819d16e902961d583b30226042c087838706fe04641d7818903ce02941e78b7483cf1bfc73d83670e4a0f7455082a31cf102961bf83af16ea042c08c818900b60dfc05283cd00e2035c2ce8687048e001206dc4d502161bfc05c83af00160dfc08983b3075608740f380da82af0e2408586ff01720ebc005837f02260ecc1d58157043a036c4ce84d503cf09cc9ad81e50aee1c941e781b70ab239fa0f2d385258a2e6a0abc10b0016044c1d783b306fe01941d5810f02ae07640f0821f03e606741b381e5077a2dd20f2c2a11d1d07861d7837f0172076407f80f116c602e41d7837f00ca1c4436b90f3243610042458247060107661c38a92833b07cc2d34157870e04647408189055a2a4a09bc0b906fe019408c800b02260ecc1d7808701de24f443c88cd070e066444b8189055a3a02087c77d036e07dc87d40a5875e4bf433980a516d9036e5c080db1341042e1d793fa820b19cc5b640b982320ebc8d7935881630064a2b4083886e442a032c3af075601761bf8b52809f15ec0274035932a46bc99e400b82260ecc1d783ab001600d402e808301620de408c91bd256214c40328c3106e62ee45d08a49033223da058c05d01060eac0058531006a019408983b3075e02c41b98bb9174229240cc87590f5a1ebc3bc886b03d61e0c41440b186f20172052c3af0c7618cc549824716d5020e02e83ab075e20ca03ecb5d026e294a02ec3af006a0eac1d981130016020c298806529920ef403e8577014a0dfc5268bef033201743c240a5968a28e40278b4e80fb14c40328c310ba207fc03e8119237a2cf40858127267901f603e8b4514722d3c36b829080fb1a9c08581990f163e2a032c6f70b2a1c948c881f305bd01763d687af0ff621ac98b8560806b0eac01a805d0ce62ccc0058531006a017405884c5097a019403e80f7014a256c2e5818c814b029405c40f78b2e256a03ec03500ba02c426284bd001614c41d9807d014a02e42cb81d90ba102e633b80d6814b0ebc1fe407d806a02c4032800b0a62017426283ab020a3c3c03e801900ee063a03ec6d3029d019603283b3075e01f4272925480fb02c41d783b300ca051c082800b0a620eac087895a80cb02e40ab83bd006a017433980b1098a12fc30686ff06b2002c29881130a160ecc1d584d90e9e46f48488e9f04161eac05290090b2e48cc12385e50c8e01f403b87d305ca0b8406380ef01ee0f5c0328dc71d5a39bc41f8eba82af00d402e8673016212fc005853107660ebc0ab874f237a42440ce841b20121d44071419d875e091c87b4157806a017433980350162131400585310766055c2e8819d03b3079c10d419d801614c48a8805d12420ebc0be90f682af002c29880b107660ebc1d585970b9608cc0f040b1801614c402e83ab0b9e426c2cb805506ce18a4058412385c219a2087d08303b1017600585310756017429685970b2a02c637f852b0162048c1eb405d801614c437f819d0b2a165c1d5805506ce0c2400585310dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c2f6904e80cf019c3858caf0a8e4f3a0b2c82f271d019e2dc866d046a14c41fa85e700ce05941c985a72512138437b859f0a4a19f488f875b29f201a416142358cda19f4237816506c2167c89c834b046a0fd4a7885e707261c7c1d583490742018c20982c5073e0bd21d0c46f07260ea41d68067098e36147b088fd270647646b38d6323560e4c1d6875b1b060e842368d6d038629521a4c46f29e2179c8448655047e093417a834908ba50121b0c34b07ea179c0b2839306c21384292932b223e15d41d2875a86c3148c11a868522c60e4c033934f0d1a0d821a5c23500ce05942a886f70b3e171211ac46f07ea53c42f3806702ca0e4c2c785470cda0eb4390867d26a2495411a85230e4a1b2c342868321e215b406b911704320d2c32a44a398ce4fdc64d43f58a42019c0b285cb0a624a24270859f0a4a15b41fa84a30cfa10da2e5c1650c2e167c33680670a42154433e85ca8c2f19b4290806702ca19f42e5851f0aa1172e002864f1b15171629187248a43019c0b283930b1e4d441d685470cda169c29892550a41169e2c785850d9643c43e345878b1e1b3c330856c8a430594033858f0cfa0e4c9a783ad0a8e1acc33680050c9e35a4925918f04d908d62c785210f65019e03385a6840b0ea49ac406782ca136c2c38507080244542988889072616e410285c50c4a0eac11a867d0c6a019c20483ef0c2e0eb487085730b9629742bb819518a22e6c3b98b9280cf11bc20d90ff0362019a30bc16509b6161c28385b90cfa171410288e9081219b430b46359616172c5864235872608d41d48b72846b11bc0b286250b72136c444839306e62f6c29186f906864c6c11a86d48c4b0d440b2461986fe2daa30bcc4f098e00143278c990962361a2e5c6bb26ba18cc3f945c58b0e059426d88e9072632441d485bd86fe2da22ddc3fd0da90816237839302ca161c1d484db0b72179c4448507082a11941a486d50df22a3c123823f040a50022dcc3930e1a32a41d485ad86fe2dba2c3c5870b4f151c9ac43fd88de40f2161c2c307f9161e0b285870b2f136c2c7854f28e24ca428090e10b9e16ec23d866d0995161e2378165111204fc2c381e109b60e4c2cb8573074219a22cbc46f072605941d58889027e161c0f08139027a136c22b845d01521dbc1a48bf50daa19b437c84c70b2e04fc11f8a8e8b2f1be409f8f3520ae00146b28d7f1b0e11c43ed45878e1a2d322c2c46f0b1e46dc15c4567a9ae319a2b1c2190341151e1d483928a470e4c1e48513a80e0ea489941658e1e3214387839306fe0ea45b3415782ca055a1b0d2890aa236246bc8d6f1b0235ac2898361179914862aa851f8dee47aa285c673181d0fde37b859f0cfa47aa1c9c711072626dc1c48c1487271c4444c851f07262d4c3868c110e1e302435983f7180a136c09f91150a6230541c38379154e2eec19e86d5049617b4606850b20be463a1fbc71111320fdc28fc6f90a3b2eec1bc8c1487ef11bc388839316a61c34608870f1812226447583f71816163c60a867d0cda0ae46078c130a6218dc97883af10922bf439a938e87ef1c441fb853f18290fde388839316a630541c38aa707620ebc57e850b04961c446098c0d0c7a0fda285c7110e1a3044336889889db0ebc57e449590122e6a1fbc711149e081c276870d18221c3c6048c1307ee115c3b1850b095e12547b2450b8b8a20dc77e43f78e2230342da84ed18060fdc2638417080a35f21c9c71106fe3052177c2ef076e0e4c361865c89f31c3c78e44e788121402254c4a913ae0ddc5ed44a986f20e244d7449d8aaa003a24bc4d30c391246881910a838b22c40e288b283b745e40ed448f8bb64692237c8c51d96246c1bc88de88d3081c1e844078bc2101a222c5db0c6217f2213c6d925c50ff636a83a528810fee5608ca30c6a326a182c669060a51021fbcc030962304a1f2c40f24050f5693592d087a70f3c2d343bf8332432a1ddd05d20c10e9e81b8d492626354a1afc79b293d04ae09593ff248e3262095ccad248e18fc560405b8452010c14f812b00ee03046db861b0c420d7c1d4804300ee016c05d833d0dfa0bd419586d51dfe03ec061803f289a19f41d38bed21290e9e021860b04b1058e0b181270f810d7e14f945a86bb535463b435b8ace1294a3d416f818a05ba1a6c6ff0a5645d4369814886330c4418c8b36865f3bfc2834149a73e0522195c6fd05f50c8e0db811685f70cf41b542f58daa0bce27484e700610bc61fd94a285db14d429f8ad085d707cc10f42e995e60c5c54642d1822249520fac5d703ea173a165c5e70d0210d2164c4fd1e850aee2ef93b485731c942e8855b0b9d0a9e38794ea854b14d423f410380e2086408142a3944a0df45db4285995a0a061bf8b7084fb1c2c3888c4484e7297c1038c8e84670f7c1db83dd12d238d20dac1b5074d088e78b82cb06d1082e29a9412840b06c40f5c4e9022d07a6044927083cf15ec2bc8c7883c317cc2fa876e833b18cc3718c8c825b072c87040cd819a3d02095c077018209f2084c12d03b5037e5cb8535171500ee01d80df05a604240e1812a810302041768fd482cb142c9618c910a76275a0adc4bf0d56121c079814a82af4b0c63b414b890e488c241411385ca1aaa06cc6f90b1e1c9205cc6ef23a101f61a381168017002c05c40359f26) (ReplayFast.packedGroup 6 0xd421e8c0d182a0d7c1cfd475073d0d7e6068039006a12fc1af85310a6a426c603435f80ce2f8c421835e873f019c41c884506bf4d7428542d79c0232a2157cc0d0c7a304a153c339055d00d601a8c6500ce317c633863d087a0fd49cb8b06806b00e421e835f054e00d463e8c83190a320431e806706fe20f44ba8b670f321cd420083af16120c5c15a8efd05ae4a5c257808d087e121201ac2a706be10f4033846d006a0e9c41e8799093e32b41cf844116250e7e03387130f460ebc472839f0849127e03387130f5e001437a812b0c7a0de45ec827506fe239419e83af06d22c441db82b5072e06641d88780806b10f41af82a708da00d423fd32f19510e7e1d98566806b10f41af82a708da00d4653806723460ad41cf4035854e10f401c835f08da00d4033837f107a20849cb91a9095e11fc5b78975273a500a23fc067235212bc37c833d276e11fc868897488ff0ebc587403586f22f5c4ba8401006911b60338c9b1932325c41e87990c320ebc5858441856a3bca177c2750dea325c19e83af16160da415a875505dd0a9e1af8c0d182630541538c10806b019c41e8821006a500a21dc37917750fa61bf8b6687770de45ec43a5871227521cfcb1106fe0ebc5b8435f86be19f4002436197b218f45ed435f887a0d7c1cf8361087a019c33e8ca1272e2c341d783a186fe2db21cfc067107a205c89b43618cfa328a1afc35f0cfa32521afcc991936456c64d86e306bd0c0e1bf830286bf019c1328a83235232242988535095e0d2e84d8c6e86930d7c40d414f8762296a01cc039029e19cc62b8c4f18a218cc336932f18a50afe19c86e71045053e01c843d029e31f462d8c8527da19b464089750c6608de3398c7e829f053c01c843d06960d841c78673087a0afc1a4823719510d2603383490cc50afe20282bf00ce53ac64f438f98ce0e3c1c8c67318c10e3e0338839102a4c721b0c66d00710d2e0a78039087a019c62f8c9b09aa19b464b8443250219cc64a86e30bbe0e4496f414f80723034604866d046e304201cc039029e315c62a8c53189e0a9e31e932e854b0dfc5b0414f8072053c62d8c6318be08de22191dc829f00e421e8067029e08dc15282a71906329c65683498bba110c26a8405232625d494092970e060e42153c43d0072053c11b82a5080a0a9c21e8039029e08dc15284d5080a10f40338851107a464c40e881706920e9c2219402869314c420291ef19524bcc9a6859506f20e1c5eb93c515790a960338c7d192e1354940883d10a23c7c0cc88210f4a15dc52d82ef056a0ecc5854237982230346048c13182a110c202863d23c1053e002814f046e10141528c83194e0afe22191e0854f32147178c80854b10141b08c9f1c5e328a11bc00518fa325c64d8c99192a13542218eb90bbe0aec1f488250a624a742a18577033212bc64489cf1d9a296a0a7cc11181a3024221840523c100e633e8038820f0de45e54039829e065400281071896315c6238c510dc6019c01c8a8304ca0a9a083c43d057e053c3278005032a105c38a82a5080a39c411b84051906328408390b4846f10140ca82370d9615a408a94830e49041e40c87e710223dcc26a90c32436158427b84410a1e07b408387670f6a16248ae85b5098e3b8a11bc06706c231fc65184d5232600e429885350aee471c638414f8cfa053c002823718ae311c62886e308de23fc365806704ca2a0c62685310a6a0ae42ca8c48846f10f411b82bf98ca317c6308067074108de0a780050c9e08dc2688417087a0a942028e9100ce0afca758ca0857f019c213919318fe328c29a85430a7e066463889d119164fd452e4237882e30346028c09080a0d241a5868328f5053e0a7843f087a08dc6258c5718aa311c627863d057e1b8c33e8c50857f1354033826509f22a0c153cc4d0aee14c4341849e846f19f421e8067046e31941d28c5e846f00141cf82a4829f11bc11b867d087a019c00282a71896315c47f8c03188e313c62884d50bb61b8c78c862b04ca0ccc19c85310a6a31345e48c4901ee053a153c2a70cfa105c03382bf00ce001432782a5071e31945838be302c90e3e2028ec506963a441a4838f0e463b5a1a4c405182a303c3718667096e302c2ca8c06854b11bc0028067121e317c64d8c99192a1b8c152847f04ca31bc2988c890dee165415c42a78cfa0a9c62b837f06910a9e03382bf0c9e001420b843d07760a9c1facc67077f0dfc1d78b62854f1014762834b1d221c8c76b838f054d0eee64d800b075e0dfc162436180ce109a11bc2370cfa019c002836118ae311c6278c510dc618ac1328535189a3fe46244361846e19f421e8067000a0d841cf8c65074b31841d0c83d102e485a1cfc40500ce3d421c9c3b116d90a9e1538c0e86c300140338c5f1936326464a86e3054a09946378ff919110d261d78b6086070ebc5b542bf98fa316c6418c7f27da109a11bc2bf05660d241818236869310f41db836100ce002c1d7867d069231f462d8c8318fe10142134349887a0b141a483bf18090d2603384d5024e3ffc0028c9b192a1b8c1a4436180ce312c601819922490d2e7738edf0aba3a421a4cc6f193614d439b42c596e62d8c5b6830116d612dc5b242bf86060afc11bc2c7046e10ea15fc3b7056610f403382bf075e2ef452783bb14790b0e1bc8bdc846b)) (q (ReplayFast.packedGroup 6 0x1f943d2881d04e60a5c37c9406852f163c39283b7280625041ca423788de163c33691b7046e1be433c85850e4a19ec2aa83cf01ae13142b141e580ce325c64a919f161505fe01a81e5054e0a5c1d8817f09c21bdc16f417f887a4a240bf42df8b3e429ca2e934305af442c16f42a783ca017401c8035087a163c8db8297076609ac11b846f0df21c941e790dc84d711bc8db858f09c209ac86e4237846e019c41c88510fca1e9413982b51df62f6c5e4806d179909ce6298ca900da31ca11bcb1306f22bea109c3b10c310796336805c82ff05fc03382be82ff128c1bf8300820f4c641cb40a1a13a15c202ec039006a10f402e81e5014232b46338067020e324440788390e2620243f2879b02fe15dc2cf928918ee16fc5cd8fb7095e2984200848b1eca0ecc0468ca916260ad486b417f80ce324442887a5101e1ee40bf8bdb0df21c941db821316e60ebc58988c9040e0ec45304213a0c23d741598195078615c40cec2d7195105fe03388510f4a0ce43578efb032a0acc92b856f078631dc26886f31951041e63380670b1e0674530810b10a2041c3dc87a50dbe1ae42c28725076e0e54109853102fd084e0938b73075e06fc4648b12833b11bc2c7891f033a2f6c1dc83b3162608dc1098ca8846f163c22b858721e215c403186cb06621c92109c5dd056a0a9a083c46f0b1e247c033880f107221443dc87a5020e2f6c37c8725076e0c2c1e78f09034207fc10988c9075e2c4a109c46f076e247c5b98f5d26b2065410c85a30019041e03383390d5e3bec0ca82b326960f0c2688ca90bba208a050c10718ca00d421e8067014215dc2c78c8f25de0dfc8e58b71076209ca050c107006a079402e80a10dca31d427083d90ada0b5c65340a1820e00e402e803506f22f64050862f0256001413a867d0e72329c2b6843f06fe4a5c5b882b5075e2c42050c10718ca00d40f280a125de08da050c0a10a6214d42c286f718e9028623780a1122e0de45ec86f90e4a0c2c1e78f090342084c002868701ae08641d2421380ce1e9c384420f86f2083a083c107006a084c02e423780ce2a0a083c03500ba18f401c834b06be08dc29885850df2041a1afc58f0dbe1b8c372872518c231641db867d09c232cc63142378e12212439a938f046d0d2e01a834b0a6214d42c286f90dee0de45e6434ba5aa0172177c38912e50b5e21f91dc83cb017421e81e518ca319c31e8067272e08de1df8b0683cb017421e806703ca08dc656836325de0afe8c988390d8220543004237806a10f403388390fca084c62b84a3192211cc1d1843f214e31da109c37925aa083e298928907c22f420f2c05d006a10f403381e518aa32b441c87e500da31d437b85850a9a0e920f2c03500ba10f40f28035087a019c62b84a3084e20e465187e50dea19f42c28ca90a6247749a4843f213e31da0f2c1e50df2161429892d483cb019c1bc88390fca2f24202806d1c5e2f341fb8bd6833b1be42c28725079a0f3c78485b721be21f42aa405d807210f464d861900ce20f439a8851103a1e9464d8c9900ba04ac002867d06f20bbc5e9405da71e0ebc5854039981a00d421e8039182a0674601851d073e11bc37c86790b1e12fc02e933f0e4a100433d83cf217e122a0cecc05080a10ec37c805d181651d40ce86330a15067620286670d6a1adc46885fc80bb1614339866d0a62303c0ce8c108073305402e8c15055e10f42768c1300ce4e5a01ac035087a00e41c78c5e80a7019c41c884526ba0e4201cc035007210f41af820f03ca084c11b83eb00a646846424053857e324453080530ace2dcc336834a857f19b415f4237887a019c16b8c7d190a203c421823685af10f416b84d500ce127c6488a6103324aa48e18851095e10047b991d30ac9127e0338839108a4d74336846d80ce19cc5868b05193d0fd63398c8a85af019c5858673192a19b48cf8c9684270ec41f4846f007200d41d8835f03ca083c21e806705ae14c493c8b7b066e19e41f5837f123e324438988390f4620541a9811909e206348ab82130ce24a6a1f5d29d19110b5e14b84d50762019c1f58b731626324419b91c310a2215ca0384011ee6203437c865b0aee1c9433683b705ad0fae0338839108a4d741bf83b102090a5e1d8879483cb083c1af83af07660fa40f2800b2511079600581e516e632442b38a6118ee081c1f541e5852e06642de837f03ca15e45b24237a6ba08da1a5d2890cf214c426a83b100ce0afc530819927e621442bb87a50ce61abc9828bda857f4a2433c853109aa019c29f92f314b2177441c85c3057e15dc5e886732609083e1af8035007210f41fa834b076a0fa425f820f0a62175c84d82150e51083e033846f09aa46ec25f91930802120c7c6843f09f215dc2e9820f0b390d2e336806707620d2c078853108da3214074862b046d03c625f92b50bae113407890050296007c7a4446d8762019c24f819908d9127e0338a6117c6210c9ae84758ce629721a5c4bf18fa326c52d819908ea14c429a834a88eb019c236c4d510a2464c7b984010aca10fca4743f5807200d425f835f075e0fd41d9847508da0fa61f48c8488eb11bc8dd84bf0a6207d42eb909b134a1ca2236c4d508da11d40cc812723621f843f48f730ef615847c5857721b111b60338b731c6e210c220d35d02090fd61d7879486bf) (q (ReplayFast.packedGroup 6 0x188400244858db2019c31e8389075e4e5c4c542ef83b60bba11bc531006a153c23a848509524d6419e86f90db200d403684950256001411b863d075e09d44eb8b1306d2080418b83b70d31125636c8a6f00ce12541d783f4892b019c1c493f9139112160ed80350a9e0bbe1778a6088eb326c239c389139d11be26d934a88db06ec018431b86360c7c06b421fa86a174a0c1c183067a0bec1b6876d03e608a410f80ff0916121c27d8411012a096408b8275036e115c43a444f81823cf221dc9d7085b0e1c4be426da7f609b210fd20d043d0fde6cc846b08e2365a1f5c59b0e49076e1d681da86930dfc1f042319936273c29e8c6e83b70ec40ed82370f2a239401a812b000a4d641bf862f06921b3c118826c869332b401a8139000a141c1d984010cfa2c4c1d383170692455a0edc3b1006a4d647be8d7b03b60a141f5806707660dfc1fad39716250fae0338b7316ca0f849fc43e7a7f22d921f0d33116d10e963bb90e0855f527c6544237855e30520edc03500960ec49ac41c78d9e08c2036c3a51959012ea5485cd0272153c10a85090bae174402584810ad2076a02fc389193501763208633157500d601a8c67046e1afa01ac05d006a017c11b806d24f20dfc0e3432f88de0cba0f4c46f03d10d36237834c85eb11bc17a42f388de0bca15cc46f05710526237814883c311bc0f043d588de0f52032c46f00c9029623780a4838311bc0e040fd88de03f21edc46f0edd029e23780a687b311bc1ed43cb88de156a1e1c46f08590efe2378a9a871711bc1c542b788de0ada0d2c46f0349054e2378152850711bc14140b788de02da160c46f05810eee237922e874711bc9f0417d88de05f21cfc46f26690aae23782aa815711bc05541ef88de07ba1cbc46f1c190e5623791aa801b11bc006439188de25221c7c46f1cc50d8e23790e486bf11bc4d3435d88de16721a5c46f29010cfe2378744867311bca3c433188de5242181c46f07cd0c06237833e85af11bc78442d588de2cd2153c46f27a109ce23790be84cb11bc7a2420f88de3c8206bc46f01ad00c6237803083b311bc77f41c7852e09b2036c23700be017401a843d00da32445b981c7075a29842b3820700ce4aa469184af032a0dcc13241c7806a019c25194472386159c8748c8480db08dc0e3805d006a10f430c83ad00ce20e4407884510120de49ae806d0aee0fd45cd8474839b18cc23a406d8ce64d3c5ea405f80ba00d421e820f046e0d7494483ad03b232445308b730ace44d416b87e30aee125202ec1c7006a083c153805d046e01b448f8a6116e6159c1398c7709a60b5416b85770b1e321402f8401168e19b4654405f897e523c245843f011a157c02f87fd0a621dec2eb81ff03990b5e9a7935285ab00d462b84a305a909ce237827285ab134c27b87e11ee60dcc5ed934f0cda15dc2c78ca9236a3212036c2a7038e10f401a820f046e01b425f82d703b3019c407884306fe2d9416a81d885af153484d42d58a6a4d7489994cd16d901b603388390fca0dfc5b0806d16ca19e42ca854d0ce64c1489942a7846e4d62139c5951ff215341e5859d098a08642ea41c7806a071c63383a90d7d099603388570ef2073404687e72396511c87a91b10aee1004268934f090a2f3c22b844f08a6187a0e3c05d05aa099401a843d04e632440e383a9054d071e0338a6110ae1de441c87e5040e0ea45b98567038e46c40ca9257190909ce10782d504ca00d421e837906fe0b5c0338839108a4d741d4827285bf0dfc1d48b6a85af49e45e883c922110b56237803504ca16549a786f705ae247c5ed82b90a9a0b5216bc035269e10f44b283bb0c7a019c9cb837907562bea16ac37713ad0a9e93c837317b60a5e1a183c921f509ce89981d9175e2db2135c9651935099601a843d041e0ea41ae83a900ce099441c8cad16e620541bd83731582485c5ed94cd19450996372853500ce0dfc4728a82846f0ea401a420f806a05fe1d4879480bb0eb401a405383ee06cc27488748073163c9a58af70ae100d601c8c5f006a01740bf8c67087a09ac0294039806a0174139803500ba05fc107866d04d600e421e80672512099411b8c77192232a453084d32552464c87a84af0802159c2418b73087e0ebc94b82b5162508de033823710722114153423780ce0ebc11b4265806a01740bf820f04d64a2421e80671936322452d8c6f09a61b94954919304ca12bc200862f09160b9c355426b88de163c8db8673256a4cfc28f85190aa9083e01a803902fe017421e83b30762083c3368795052e09ac5898ca916e60b1615a833724da38043cc83dd05a90a5e27086f70b3e429ca2e8673223e0b5a135d28900ce08de41c8851108a4d742d685dd29aa019c26986e50e620cdc082420f88de163c8db826b256a146c2aa417f80ba00e401a843d02fe317c63388d7108608dc029c20f00a508de3398c6106f24d745e5853103cb1be42c2417f80ba00e401a843d02fe079411b87ef052d0a9e9ae846c852f019c41c87e5108a4a24153935d0ce60a5a153cc5718ee0e8c648429798a2322c1d18c70846f326c627823714b509ce2cf86730a3d08de0338303161619b464b82b500f5079602e8039006a10f42c7866d0ce6147c13983af046e0792139c0350b1e0174339851f0f2a19b401c843d00ce0b1441c8851066e) (ReplayFast.packedGroup 6 0x5561c48a14802b134c371860f0bc6178428b8515002a07b47a9815486ef0d448244373877652f484c88e685df04ac00286fd04ea13a43ca42c38712284a15bc3bd0afa44b2135c2d5029108de1bf8baa840b0de41c38aa283b7138c1d141bd8a26069601a8021195e305464d86d907822f6a0cac54f056d008601a82c304d600840338be327f9060e2a4909082bf1b342bd857f18d9041e15a92b6820b15ec42c40b9827e476a057c67f0d02035a010c0210772227c5ee406d868607e41cd837080bf081c04780ae80a71b648d340358172017c64d86d900a6275c036803500ce041c5b98105075a32445308207107a205c1b98bdb269e19b42bb8ca91efe47748ab84af087e1004235848318ad041e1d480b980be326c02989d700da00d4083815f03060ed460a8b73066e019c7be8c770ce6328c2ed80b909a24f920c1cc15076619cc651826d16e61b640338c9114c221447b98dcb18ee3ddc64284db0db220e419b85db0f41057e083805300be275c64d806d006a324436c83b114c2081c60a806711ae21444048f730f4a0ebc58981a50a62152c8e58c770aee4d043398c85194619b487085db195210fc7074107806a01b4029805f13ae04162a78105123e041a02fc05f0dae019c0af818304da0dfc1e48343269e43ec5b48577075a0f8443882ee83070ea402f415f80be01b401a815f0a9e04141d4826d29f6041a0afc20500bd041e33d80aa820b166c45a405f82be041c02f803500da06540c1837f076a3df45b283e10dca019c31581048307041c02f803514de012c0c1419582be017c03686d700ce06541bf880f1086002c1f08440832b00d41d9810700be29bc0c1c54f039e1b5c1bf8a3d09e22d4a0afc05f0f29041e9ac805f832a017c0838183006a19941c3837900da0ebc09f86d700ce214441e8f73102e06f437c81db046e057c1bb86731eee4c74638415f9112057c2594377920e057c55a423791d6057c55341db9212057c55b41bd80ce1b5c40788431dea4d743398bd4830700d40ca813f00be06f4487826b093e0e1c37c833d1572092411e832f072e4f641b68183039b016c0c4419580be041c01a86d700a6273c1c384a912fa1be44e68067107a205c10389b710ee06f40af81190522348c4e581950fde48d40ab93d482bf0cf4124823d03b20cbc9e386d4829f155c88a405f806a014c02f813f029e0d3c03683870762221c2428a2d0a62152c52b8249047a1b9419781cd0802189a083c107037a01b401a83af02be04fc2a791db11d2142436586d309be19b4078905701620e5a0e4c63b1929057e029806d00ce273c4db898b0cda2c144e94107869e00d41c381070096153c242410780a6017e1d8897280a7057c102815f26b208dc02f83891922080464d86d9037a057c10e806d00ce0ebc5898be3070a1ee456080530fde19e403387130ef621443d28c15123e06f4642819905221abc735811917b602341e981b7077e08cc0834053846e06f402f8389193632440338be31012080436c815f00da00d40ab8c7723964d041bb8577190a2f6c33992350cda1be4029405f82be4d640af83af040a08dc0de805f006a29bc0af806d07122c4c60a8c770402076c25486f90cda072426d934b0b1e13b20e4cca90cf206f464284d708de315c25f8bed011a12342bb81c889db19cc029c0530e49123637c8725267e0f3c81d446f8ff2197a11bc15f26b20ec41c48a6083b706540cc846f19090576408881d277101b60ae806d04da1be40bfc34307920daa0aec3a900db076c0bf803500ce127c36c806d02ba30546568a61046e3244103885710a21fec3d281a504da2dcc2468c8503320a447ae8119076e063c02d8366891b019c26d9115224604c409e84012812109c1a587051945069648f813f222a32140cc8f770d5e31dc0d28bda846f247c60a806714de073c63b8c8509ae06642e188510aee1e94357823682bb01b40bf8035070e13ec01a817f00da0dfc24f863d09da09b446381a5006a076c0bf849f00da12341bf83e102b913b603384ec891b0dfc1c381cf091a13dc27dc917050a0adc55f44f7870e0dfc2428a6f0db2019c31e84ed09e3019c1368b67118e2d9437c819909ae4fcc2bb82b889db04fc28484b788023d42246c8eb16a60adc5534485910e28b415b8a3c80db00d40bf849f0db2076c03684a926b21be419e8485182a275c5308201075e2c4c18b848d0d31127e4878c9b08ea1e541c3813f15721256124823d06c3076428141a5834a372a11bcbdb0df20ae20e7c4db222a4d2c2c781ce82ff05fc36c82370a62076c01a806705de08142a5854f075209b414286f9079241041b08c9118ee2dcc10393c106f6315c56092b904e2019c42b880d23964d042bb8c8521a643821b0c63d096d0bbe530837f075228f20bfc17f046f00d4177854b046e076c2988067092a1b6424f815d195a324463b82072782472c62b85770af2321426d90f1033a43820aec49506f20dfc1b086f9096e04ac002815d11c913a619e836c896f019c96a93f918e90d86033943706c22a0a24fc06714c2295c95093f8892b076c0338c0d1936326452d8c8904d61e5436b82070df20ebc585831723963fd434c42ef846e155c1779359006a136437b84a900da518419e8475090a30544eb820102160ebc3dc882f162623241db938f06d2)))) (q (q (ReplayFast.packedGroup 6 0x18bc1f4c60b07cb1b24075c6d10d9e03aa1eac0ef0c5e075420783e50c1617ac1ed4393802a0e4c03fc54b00fd0e4e00a821301de18bc1c980cd0c16102c20983d5047e423c1a643d581de0b5497440cd8bd203321c9c01504261bfc07783930816104c16a83e9047e4924018827121f613948479429298612b4a3385e707a90fa607780150726102c20982d504264ba21c9c6ff04260054317860b21121b3c36885e906d6423ca1484ad28cd0c5626184bb01ad084e00a80ef0c5e1bf45ff85e500a2084c18a8213002a008c5ff839306aa0144077862f0a22440c7b082ab07310d5602885e50dfa03bc317831500a21bf431784190aa20fb4679805b06aa063a1c9c213002a2ffc02885e50dfa008c077862f081e102c2a89289241e0b5413c805b05ea00c42d4941d228204541c9821d078a3acc72b8e97037e1f221c9c01517fe014420580ef0dfa18bc2f28213241e09e4018840f0aa20a2e02d941d031d084e00a8bff00a21794077862f04260a2c31786fd002a17945ff805101de0e4c0ea84d90a9643ac19882d5275a07ec87d439387d20054109862f17fe01449c184192206059c219934704f6112ca1494c322120cee00b8254862b0754177d20f04f21472145c28b03aa13641c7428b8832440c2ac848502cd084e0778bff00a2102c16a85e50dfa50cc04a836c83931be41e783ea802b00d400a404f86ba0efc26286aa802b11cc2b08015009e072407781950c31012e1d6804a83db07b47558cc4824b0494663853d13c904962a1853513e9046e269936681030ef499040158726084c1c9856518be166c637853509a6242c4868067193a0a2c397804f03920bbc1ac86d70c5e296c1c48795075e09245858589189e38dc30e919310a21fac43181250236100c1d48015181a1cc46cf833b00f611242c185810e5a0c54040459b8726013c0e480ef193a186419e84750492442407c854d076e09bc42793af0291110e22193728acb0a2c64a839385de013c0e4828b0c5e18cc2b28c710726318429a84d300ce0dfc9b38b6d18a20ebc1248589909a12fc0ad8575064a115405192aa8acb0a2c319856507270dfc1c94565851618cc0338c6105de013c36b8a5d06fe2db41d78b0d0aca0f84628840526c610fc84f888118fd15962a685648aeb12fc5c7815a8a2f0f3c2d28724809f00d40274469824e187216fc62f0cf603bc1e98679077e035c26186aa846f3db4a19404f8ac232242b08c9d08e60b7c2b082130e0e013c11b86e30ac231bc2be8c0d0aea296a027c04f0516372a027c5611912013c2b08c9c809f11a42b0804f27d21584109856106fe16242be83a9148a2e6c28b88068b13158463745678afa1622234c561009e4fa464e8561046e013c1bf86e308d228bc5c18cc5076215f42b38a6888d3158423483b116d516264328589225915d61de856688d315842ba83bd08d1162608c8fc488d3296c2348c6e8aeb158460645718a42052a239c56108e5013e02782df8ac20b7a210ca090a7e278a027c561191215840e4828b193a30341de837f16d60ec488480f914b609c4027931107ae530c63e94f9223e148a1e8d0eb0ea24564a3242378ac20a2c11b8c3506fe0ea45d542378ac20a2c6a386e11a6e0e241de8a1307a21c1c11b83b114ee081c896866508410f462b0828b1a8e34dc1de86e119ba4eac1bf8bab076229dc103804f225a0f44690857723da34022b4c37f1721159e103912c8ac30a2c3198561194915961c489d08ac31584145863306fe0ea45b64561851618cc60783bd0dae235c9fe455d805e007c12b43838706395a252d235094a14b20e4c28b00bb01740e48ab8808306340c880411e59156e0c488e10a0d151e8889423246914b626d94c08a4b076436a452389c21684885438393de0e0ca1d4521817e4ea228fc4db0da914760ec838e8a371c2c36b851990a2145e781876a8a2b4f9c6694513958e14e456444ed84c213aa1e2cf4324a227ba1cdc3c5078e035a1b9c14107350a2e27682ef06e619cc14586e10e160cf437e86d706d6143e1db919a8a17142c281850108120f6a285c4dd03b20f6c208850889f717c436785ef07b6140a17bc48305ee121a27bcc6f0a6a317a278cab30a6a2ac2276c373285d12a6314852c893f0e244be448d8d9e188c29744418e9e1102242c629089511bea36850287c303bc317846e86e70bbc1b983e907c111be25f92b5078643f2220c41b212107060e0850687d309d437e80ef0c5e0e7e1cf8367152a01bc3398677283601340c4437386e60f86445935886e70dfc1778673091a0dcc5b283e10a6214d42208b6287c318bc177867306fe0dcc5ba8b6504ea0f8424683e90cee19d4242862f04ea19ac0778739093e16442378264893f15b42b781cb2621110613a86fd0e7a03bc3178440887310e429a853d13d912361bf848506e60edc5ba8b6516d215f4427437789b60dda242c27506cd11be1df80711c650dce13a86fd0e7a03bc317837285df0014095846f05de18f413a80f9050911be002812b06fe0bbc13a86fd0e7a03bc31788e506e70cf4124837287c3135c37e836d0afe1b441f0446b8afe367a220c1c711d2140409e83bb11ce0fb4a5e44238e164d121f0c6e1297a108c28a87ed1b610f0610c800c8773165415c439b826a00c21bcc4d302a107b629e853513c5) (ReplayFast.packedGroup 6 0x75406582d5064e3dc42e985d70a92153c9f884db22820b42065c01b082a032a03ac229241d007e00a862f00260754020802301de131425e801f047e093412581d905aa00c403a867101ae0ed40d5811707b64d6203ac0150082008c00984c5097a007c125862f03aa0934077823f03b20704018810d11d201d417380d10d290b9e077862f0725043625e9033098a03bc08682e714460ed2173c39b0769070607781638bca0e3a00fc041097e005401184af0c5e004c0ea80ef003e514438581630802182c06586cf0bd642f41b9850682c71b5c0b181c108f2516454441c1955e18ec6284163945a18ec52e40cb8c5e0754077860b0d9e1b240e0401f897a131431781d501de1bf45ff85e500a219dc06b82ef09b2152407b4013802a004c12380150082004c01180ef0c5e007c0b180cb0d560c948c282e70cde53141cd836685cf005402080230026007c065862f0d5646141b380150082008c009801f02c618bc06586ab117e1a5425684a7061a440c17340cb802a008c0208013003e058c125862f01de131425e839907ca4224a6281ef01960e6c1b3805b05f90f9600a80410046004c00f908687ab1c0434a43998c5e10da1c9c31d01ad0bf6070849d07a90b9e1db85d30ada07fc69886d720890b961bf917082c718bc077884d02b60c94253824b02270ed41cd94d2803f18bc37e8bff0bca09d4288840b0b3a483a009c62f0026044c0208013002a008c317801f05ca09049bd9103097a093c12882fd08023d841a594510e164df41d5801728120b9c0b142fd81de18bc30590890d920d8ca3392fe85cf4df4278853529390b9600a862f01de1bf45ff85e5049e032c33b848507da33cc02d867505ca1aac26280d7073203861088188803f0b944264013802a18bc00983e5005e007c12a80e107525312070c0150c5e0f942f4860b005e007c0098255222e008c054804107d20b9c9bd802d2206514436b80e10d5612f47ca8695075203440d98573072618ec4598b0d18a2023c52e40e1802a0f94017804100460fa4173937b06ce005401183e900820b9c31782fd01c10f9600a802300820fa417380130c5e0f9424240e1864e038426287d680270054020802307d20b9c31783e1109a15548c28f3b00260d5c214401386ce004c0c442e781de2ffc02882e7005a0fc4155c2ab1f2d0b9e5ff80510bca1bf4077862f241e121416a8279109a056c17a866b0cea0b9c23143e9802a008c02080ef0c5e168c1f488610922146c2cd81d68a3718bc37f822d07d5124621b87d70aea164c24844378dfe12fc25e91030a36171c88584371e5e43b22d1c6ff0cee167421984e3268e3e5c297833d0b43530c87d459d8c5e167435582e70cd62ffc02885e50cea03bc2428331216e056a2cec62f0bca19dc33a80ef097e1314881848501ae10cc395459b8bce50ca2c4c1fb0b5d160e70c8dcd1ce63e9474b45818bd609fc0084565878e0d9a26ad41b06cd058e8c984d509a62e3436284d509a6058c5364561870e25b2295cc1b0a723072145ccdb0a72333a0efc28b06d9010600a81df04960104926451ba2060334295860b07da1212109c6ff0d8d0106317801503be08fc01180ef049601040ea824d03b20f6c16a8031022e0f442988213279d0f460c6818f00e24a0a109c0150426077c011824b0c5e01040ea80ef049a0b541e886d706fe1c2c51e8b6916ca081c9a24041802a077c1258213008218bc88185650ac24a2428d93ce8ac3256ca5080cd0ace519228dc1df00820054125837f16d2158428d8b648ac3005412585608acf0fb4305456580824f3c2a885310ac31b8400a862f22061b5c1bf8b690ac2182c24283ed221615dc3a145618bce537c5b783b70e4e4fba242d0730c15077e10982d1002a18bc0ef81d5042603bca17833d027e0ea4107824326f6137c08b847386ce07dc02a444ba70e072a135d3a51f0d077e10982d1002a084c020862f2206077ca43802328a21b841f2860b27063d84201925525d6093c135836708e60edc0c880131b7a2acc55b8567156109ae13f805b089e06420efc02301de18bc2a892e907ca0d141a38343067a182c92a805104d60fb4a14844b06ce51340fd907103bd112e13f805b089e06221c9c70b155e2aec55e84431569010600a83930082092c92643d586fe266214fc0ef0c5e0a7a1c9c04104260b461c482d085d703bc3178363072e182a168c97d0c76274214fc03106c607ce205860a83af083c2f483028083005401180ef07260f542a881d70816104c16a8041047e00c40f9818f031a01c414f92830d36045a0f9c62f03e63cec355801503ae03bc02081f3053e0d9c0388247042611ec25d839b282a519a0f9c01500460f543178041072615440c881f30d560baca6941f3808200541c983d50aa2075c20980ef0c5e064418e802304964a2c16884af21060c540f994d3089631e46348b7519264864531444b88f615cc944855102be3b4c1ee8eda85d70c941754041802a075c205821307260f542a8802301de100c020812f041d010620183d50c5e10a41208485032201042254485889e09fc1b383ab283511ce7ca844b9e761aaa201c18f238206321f5c36d1f360daa0ebc393002a0f542a880ef0c5e182c36886c907d6091c12683630e7a09c402d819106d6063c0eb81f3062a122a1f5c213002a)) (q (ReplayFast.packedGroup 6 0x1af4279404185e606b42b9402180264fea00fc3a900410056114827e80270054009824b003e4d62009c013002a1be4086804f02da01042f28254803f005400f804f021a004c077862f03aa093411f81d90df2062c16a83db02261b541b581170c0e0f3c1e491111f0606da00fc04f002a03bc00f80e7067a090c12981d922820102073c01f009e0054077862f00821794099824101cd04ce3178015009e007c02085e5021a004c37c80ef05a1039e03a860a803f013c00986f9002a18bc33981d501ce03bc00f824326f5039e0778013009e005431781d50cf619cc37c80e7048209441d981d907b60b5417586d50c0e160408b9111079e0f240db40ab8cf607242a780aa81cf0054009862f045a19cc37c83ea809f039c00a824b26b2039c00981df009e04cc142404f8392013a0efc0150026039c099810d0aa20a1437c80ef0c5e09340ef83630e7a537c8c2805b0d560f2c0c841df849a19e4317823f0df20d040ef829f05de0cec1e794210e49077e1a381de8683093433c862f047e1be407782f5068e0a7c1778517067719e4077862f06ba0efca5c42efa30a016c3558fa703210b7e1e7836a83af1cf417741338026039c00a862f0df209d408681c10265039e0b68041002619f40eb801301ce005419e914101de0a0c37c93b70c5e1be4343833d228203bc34481c922060b5c243827313660daa0ebc16d03ae01020a2d41d0289075e00a80e7067a004c31785e5021a03bc37c860b0aa2070402d8095283a077c007842c81cf05b407341c18bca33cc1f6920e82db50bc0778013002a19cc37c824326f6094c19e82eb005a007a086c01503ae004c0e0810d01de18bc12681d505aa47cc303816c821b136407785e5021907061bf801503ae070416f824b06810b7e0e0801503ae0b9c1bf80130dae03bc31783d30cf20efc16f804f0d5612bc0b6824b220610044308b6f24f2442c38685770b3e20e47e587e52955070600a81c103ad0c262f2827528660d52181c6f90612217a0ebc01303ae005437c837107d603bc00a860706060d1419d43718c5e182c2f586d128d5075e1bf8013002a03bc2f286732866075c97e430986120dc2027c0ef0c5e19e4027437389ca084a0b6c6f901de18bc305824d0da217a41b1908f02da4b3219dc05106750436382810d00eb103403a435582ce062a1a0cb710c6e2db2182c1d90a010aae26f818a802f17347c14013802a005c1bf82ab002618dc1258b6c80270054009801706fe092c5b842ab802e005431786fd04ea33cc2f282ab0ace239a17ec2f30ad90bbe2b3818a85db283466b854513d10b9e37f80ef0c5e179c844859b048e08fc0c58395072e0fc41a183048557005c00a824b00260704142c2850c6e0e820e0c62f0bca09d40b3943301de062e11f824d0061005e00980410026005c0c581c1002a179437e825581de18bc0ea82aa849f076408941c1802a03bc26c85490e9e010428085e5081a0e3a0c5c0130082005431785e50c16100437e818b04860cf4077825305ea0704127864300ce2ac455a84f125c1093e1c38013157d062e00980e786fe4bf200bc013002e010631c8abf0c76328201bc2ed0a25007e39e820e802f00542f280ef0c5e0104120860b002e075403a4017802e005431785e50082182c12780130aa2062c12f801f08164c3c00789c913b227144e689d5096236e200fc0170aa24a2400a80410316097c2f282510026093c97e8241003e1bf41ac80ef00620b541c7941d05ea04542d4800f070627bc74b8e731b9a3bac01b80e707023f5a0c5c0170082005431785e50c16062c20583b306a9062e00b8551002a1794020825104821bf4077818a802f005c020418b80620b540ef4041802a03bc0c5833d0082090c12981d9228101060c5833d069e010412a92c30aae00542f286fd01de097c121825305ea45042d4813320060e5c1648115076208741e28e971d66395c39d8dcc85a33e5c155d20f04f201d43054255802a062c0e0c5e501de0c0a0c5cf97217a00542f286fd01de18bc0998051045a0e3c0b1c0950d3504ce00a85e5021b18bc30540758bca105428e4041802a179437e80ef0c5e182c02880750186034c838810d04aa0cf48018040821b1bf411484ab19e501d600a862f0bca182c02886fd021a04cc1aa83b104aa3e5c03a413380a203bc099802d09c60aaa099c05105aa106419890fb0b1243aa086c0150c5e179430580510dfa03bc207840b05aa0434907855104f2077c018410d81de005431785e50c160144205810d09ca0e3a086c0ef002a18bc2f2860b00a2102c16a86fd28ee00c200fc0150bca004c317801f0c163e5431785e504a2182c12084a10dfa03bc96b84c7099a1204207840b01fe0b54018810d0ab22dec1c7941d022a0ecc928895512e5043606086fd07560f5c87d941d019715440c5401f802a004c2f286fd01de18bc263860b08f6102c00f8303241e09ec250907d07523d7a020c20f076204bc1d482fb0f8a062200fc4c70bca182c23d8341026648aa009c015003e091c00a80410026007c065810d0c5e0754077824103b20b44089c3db11d1043606580ef0c5e09040ec81d502c5007e009801500460104317801f0d56043419281ab0496044a0d5c0d3095a291a089c62f01de1aac1928112821b01043178015003e22fc35580ef0026) (q (ReplayFast.packedGroup 6 0x19a434282c681b309241d880d90f7e4a22346c137286505562ff81548083222426d85a30062199429f804127b113f635685f700621b5427e88c08413082434646af86aa0cbc36a8f6d072d1ab6204892900c1099e1338a828d530ff436a836d04de07620cdc3b1033517fea0b86a884cf1b8c372838913e908d622b823d04ce1b3c364823489eb1b5c308883915061f943718d2d143e33a427a8a7e83370ea40cd43e9895a10d20cdc1bd0336183c009861107d1066e0cd860f0b1e1cbc2c8c0130e12210c36b8611101e1c448c78c3a833706f40cd458780ae120a0cdc71503360fa630780130dae161c42187090d6a1acc41c88150bfe0fa22c3c813101e1aec2ff859081b3161c06c419b8c1e1efc00986d70d5a47d438486b50d661b9441c819b1a011ab600986d71086212440787350e221acc8c78c370d534e3c58046a784920cf407c810f04de158c2a186cf025e045a352d38f15fe2c64a0b8b1c8d270bcc020458fa21203e413894c3262244a206cc0d90392163c1e690c5014108d6a6f90f1287a08d22c3c6f9067a46dc2c3823d05e91a462bb92a68a7f065409f8089011649a4474452b8a5614d429f8c228d1b080451a467f856a288233ac7772995199e100820914e5198e6a48cbb1a8a35343788d248cbf1c2c3878d3488df140423790088c8721f422b84348c833d8c9c7463d9a2a289c67785370b6f16dc51343798a6e0de2319ca1719c2349461c8bb314f505a6265863282c305a40b08da887270e4c3ee463b897e122c45e814a8c73447c8478637805e0cb2312d1bb032917c64608624891f20f424785f08c6b14c484881568c6707d410d85d68c57141c11e82490b6918a62fa8542860b050418246278bb216922b8d06f0ae2105a180c415060106961d4824b034918961aa85068c4717b4340915f0cd10e9e1d386028c3f30e415a8b2e8ae3107436482688083115c8788041291a15c2218c43122c5185e2da85068bc7106c9ec834b0be6178a309c0c124c90e4e8649361072649d2307c3a9034910c688f908f07f210c421a45f181b6353a271c6d309c517be2f9826984d214722f1c43501aa15b22f0c0c101861a4a2a1c68b07fa031c2a145d584fa203c7a888630b7d0cb62f98ffa85ff0bfc19645cd80e208640c845cb8e163f320afc15f0e2d171600382b08b87336467684b11961046e41c9323023516fe61c8d4d282e351223bd32f1ea211dc63143a7a2ae0e9a08dcceb1982046c688426784ce19a2113c93d044d16e65128a1d2856285a2dbcd1519de0de45434383843a20ac1c145b58d9e40940ec45af9d863b3c1698e168b4f176c2d2c6d92659168e01685668b3f180c89b84051979078e4fd8a0f13d6285c50e89df03c628922cec70f0e2230ba2c8c70f0e2230a20e8c76303a200c22c4c9331276256429989428b0346fc1b6456d858e000a2b3c45d2811085e6768a25150a34cc10b8c428a2f049428b4563a04a05222a3d1f523ce258a2a1c5f3019e1a4a28ec4550cd1146e999856e87f70fec0ed45179a5646c467344418e2230ea143cebd050e3b520c1c5490306400c220428d8a92060c1f68440845b363c146822c82eb075410740e794c2315c63389d701ce2c4a0b4c88f02ea05a471144bb8d56130c25d830b11da035a048ced51d323b2476e8e590122386a0e2c1c51141076e96781db006114562f6889c8a2732b462b84b1192105860b08dae8903090c30484808a2319bc22f450d9fca2ce2279c91511fe23ac45788871be6241a1ffd16307fd079e9a68ca882bf057c36681e71925138e36883fe89570ad41e24241920621da07ad501081e11949438049065e090405180c301ea119c7b34461a56a12fca4781f51f9d113687e84bf089a07d481d43c98bbe4b742868612807307241e4858f0142129c2308039005a06ca1e4c3c901b112960e486870d120b5c2b180d6889b12fc22692b4893b450c1dd838e822700d45ba401f803e044c9fd44918332443a136c1992925007e00f826c821b540409f810c859f210c4228813059d0ee62a683b8891b2c7429a8b24890b338c29a8d06853f179414f448184a60cba23dcb650a6a2d8a23ccb9b0f0e4a52231c535150510de32681f302b6213425383bf08ce08442c8933e821b103c1f2810d0a0d10b60f9820e8853179444e4301881a0c021e3c03518d103362f280cc80db0f1c03644218dba3cfa1fdc6c909190ee637b83b880bb01741fd4419897e122a164c3f105910fa601a8c9c83e717a40f943e589ba4f721e5c06727790f16386919c859f1b6416742918e220a4219fc6cf067d0496092925e87470e8c29a854313750e8e4dc853d18350e66296846101a60534252439381a6151a1c1c9791d5906f612581bc87031b5480184fd173d0dc620d850886ab137c26e82a6868313648de874f026a0e8a0b7c0c702dd0cee63c853518d106f644581bc85df14c4281872885d7310454142d19d32396475a873b1b9d073e62081cf12890a7e37a82f48517135c2bf85c28417082c665854313f10a1666f85351a050956250869084a30a2c29f8cfe835f06bc2b9422d9a8637c46fd8e74840b33e428a40b5816a15ec67d41df99c6150c50c416d974a1082099c17304b5039e04780e68043008400981bd0227092c102410d89be083a035c1d900d5039e0908000809f) (ReplayFast.packedGroup 6 0x14c41d8833d258604fc28184950d9624f40c9805b06d200d40b742a9a3760cf40e48679088e0efc142c2a1109909ae0a0813509f9090609f823d07ca09241d8833d03b20a9c08b824109864a0c0c4805b05520ab425d83668483510c0a59283094e062415687d683db02d4050800d0c1e067c2989289097e43f412081ed042a086412480a30c7509061d881e501e108c60e4835c81cb036ca21863a81b7510c05140a1801a183c19e80a1006a036c37f84d90cca060c11885310a06538c29880e520ae18d20c1c6ff030508c662080130c222a0c3718ca481b7067c30780a10a6209ac0068035048208c46208013047a09240ec850108021b5ca7580db193d09ae124813f0a0613741b841378026099a050c60f0142003401a8c41026e004c23b8474826f08f488480f904e2016ca0d8189046e04da0f6c531131e0e8c4f3843903da173c1de82b50aee3ea20cfc60f001a00d4397819e84bb09c414e8f9082bf062413586aa826f1bfc19e8249221205bca618149058200c41fc852e8143003401a860f00261cbc09b80a1050904de3978c410dae04dc27b833b28224d34428883d1e06201440b82ef0792110c62441378e5e0baa050c60f001a0ec401a8c410e5e04dc009815f04ba13dc19d934d0dae214441e8f03103a205c1778b1723be15dc21f88b501410bbe62894ed18c109763078035001a067e00982ea82bf183c01a800d002614c417541378026067a006c3a904ba0034124823d006a02d4307815f01f209c414e82a107620bb41ab8639109a0cf42b185d90026440490086ab0a621004177813704a205bc2a383831086204c2fe88f512bd0bbe444852306290bb607c82a1053a2134124833d047a0bb42b1415f84ba0034124823d006a02d4307833d02be0ec42da8111026a140c177855702b6213422b829d06590446088825085df0a843078013006a003411e824902be16d405a825d05de17c42008671058e10ac1c4872f0e12210c42088131e06180c50c89f3137e11ac500442b80c60554008441d897e3d94230432d8d36045c161c5b106cd09761d4823d0492097416180b484bb183c12e80f90752057a12ec3a904ba02d4124823d05870d5c196425d87520a8414e860f04e20034124823d006a02d4009833d02be158c36785d907621aac33786610c720b0c39584c5213e035c61885a510f613d20afc00d006a183c3978284801b092411e8035016a183c00983b104161cbc006841d075204fc29f85b50be2140c02085310e12210c42488411026207c781815f0ce20974128842b2049097639e94e109dd057e200825d053a0a843558f2502be3fec2ec85fd0c2a351a20ec00d006a183c05a83a9049208f420e8357073910ae0b78010873b0994128873d09de0d9c1ce81f703dd1076105829d0542016c1ab8355909a15440c7400d8c1e00d41058249047a02d400683a9027e0cb630b830588364f641a5832c84170cf488480f9041609c409784e5022e0ea4988400d86ae00d4397860f016a0cf41d486710cde0c141f88c3106aa01c420e8581031a00341b3441d80262d2a1aac3550d4617121aac01306a90fc6124823d1c4e0bcc0cd43558dae019c4078a8310c614c419d9289199a36c2182c0b5053a0a8402d86ab031e19bc215818885db18e4161c55922e90a16394859084cb00a420e88c084a30ff413480308417092419e910901f205bc13783fd0291077e9f8826506cd067e9448a8283370d9c0aad311298615ba067c03108ba0e2a05ac1bd016a066c29880cf09b205520b6c0290bee47ca067c0cf0336090405a823d049207640cd853102ab0d5c281411182de537c81240e5826a050401890030609033e05a819b0a62092409f823d0a12140c1f884df06aa033c1a580c70a62140c36780890cd21a3a05ac1bd075202d206ccfa12462369205ac0b5006a310430780130336036436b811103be203c417886301c90446620932f0b4a176c1c48a1a81cb055416140d98752183c1248035033614c419e80d90dfe442407c80bd02de09bc1a69099006103663078013033602d401a80d918821b5c1428485101e20bc43185ff0d4a14d468040d9a65e4d3205ec12f0d6d02d61d483b1017a183c009819b01b202d40cf833d047a09242b185f30d9e14c410580f7036e18a408880e4817b183c009819b01b202d40cf833d047a09242b185f30a62149c176898d017a05b418b927c82230444109420b98621b5c17693971319067e21c83a3131e082c0928641282d02d61ab823d0ace183c12483b101b2066c29880130d4e067c31480b5204a15b415380d101aa09a42d985cf095e30c436b880f10c620bc2468285090a17fc128448d8dae20e440a913704a2167c67242518dae203c417911d1dfa0f742468b2926422c7a05ac72f0dae0944295820502160ef4431916d016a21622b3c60f01b2066c2988357047a09241d8819f0c524094217c23d05e6159c153419f8d6e063c364805b033e15b20b2c26f06d9036606c819b0a62183c1d886b1085e05940e485950f65059600986d705da26340b6838902ca235c5f1870f13791ac637c85310b0a1efc90f40d98336183c12480d9047a0d5c37c853100260cf435b86b10112022c47886690bb21aec36791090e46256a35dc6d70b4a203c1428165116d1ade39e805b031d1ac61fe80311252))))) (q (q (q (ReplayFast.packedGroup 6 0x3b920d6c6db0b8635ca01bcac5159a2bcc56d8ae3035a00dc36d870f239904be097813b006106b656d8ad70af22b8a0aec15d237106966198c210a66309a0cfc6850d06035a0cccacd19c218fc6764195856610fc3ad4183966e310c5428d531a660ad40cc83111d09053e09f9111096622242f283010a3d053626385131ae621447b98c15190a32445308f7718ed04d61948a8d15e22aac51982e915b60ad40cc8e84822f08b44bb40f5a21a03d2088c1110a8a14e44bf411195a214f44c04105801a0412087c11121061824245401f822e007c0874117801a515201bc03715c62b5c2998acc8223420c1e1410f86ea2f6a083c1d911d104169ed911081cb115c89040cf946e527c529406b8486094c035405f8c4e1b52023d1b7094a19f401c400d834a0cf40e983a90019010616b8486801b0ec40064033877a041a006c05f034a0ebc19e8041001a00cc125823d049208dc13281f4806707dc0d2800d0082011c1d7805f04160bb2006c357019e010402f804703ee06941d7833d001a09f4125823d049210f40729289006604140e881eb0aa20f42082c8511e06068c42a8fcb095e510c051814b094e2fb2019c27d087a03944288f0304ba16dc01981d103d60d9c0d680548067225401940cf86ae010402f804703ee069419e83af001a092c11e82490ae2099412880cf073a0a74150805b06a9033e2aa841d0d2608742aa87290b52068c72b8eb302ee275a020c041021e033c0a0813500be069437f824b075e0cf413586ad004e067a067c10f028204d402f804103ee069437f824b008e0cf400686a9019e46ec4b5896111f625744a689590dd20ef436c8104821f010433281f7034a1bfc19e800d029a46f4900823d01f21a34087821d072e0a74042816f112208cc113404186ae0104023805f0be21004088862503ee06941d7800d00be092c023827d048203bc230895c822307dc0d28041008e097402f833d06da1b2c2818557097e510c0d5946706cd01060fb81a5075e017c154805f0496011c0fb81a5067a0ebc2f8823d049204440208457029e3fec0928ef6822307dc0d2823d049216d402f85f10802092c1d7833d001a09f4088811704a203bc7a8895c822f045c0db81f1039a0cb2088c1f7034a08f412485b50a06017c1d78047067a04442ab832d024b0a74142404783ee1a2c0fb81a5075e011c37f818306761b3c138833d0dfe0dac1eb81fb0862442a023c05f03ee0ebc006823505be092c023812f027618a48128269054d011e21e811904fa011c0ca883910a2049431e87e51e06145c96e93970a190b7e02f81a5075e0aa609a8141047a044211ac1a5075e017c11a81f7034a092411e833d05521b3c364854311e60c8a154c1a500be0cf41d79025067609a419682a6842f1be416f41f5829200c4128935507e601820d3c9431276162424b4195950a33245128201042d04960fa81950c6230f46738d2b024a2ecc50e415f950230fc6978ceb1766288202fc3b10752017a067c4db1112168c154405f80be07dc067814d8b1e0692067c1f7001a0534175824b094610f40d3814d02be04bc00681f7075e017c175824b049209f411e83c90ce2457c48f80ce82bf00340fb805f029a0bac125843d094609f41e4815f034f09f40f68c9a82bf069411e8249067a389c21782f3022e057c36494df034e1cf20afc1a51c4e0924217833d047a0bcc08b81ad075e3fec22d83bf05de09c402d82a101ae1aac262815e85df069433883f085d7017c0fb813f060a092c17b414d83ee003413e814d0e52092c2519449029a0ebc00687d501cd053602f81f7034a0cf400682eb026a0504296824b07060bbc1cc86df08b2326ca6386d909b6066c068814d06ce15bc1db8577195e3de4431872719510e0e444842e85d7017c26d81f7060a141c1258392830713a40d2405f86ae07dc0d283af0faa0e0c02f824b001a10e410580e680bf11ac0fb81a50706199437f8c31075e0cf400682eb08ea0464a5d824b08561b640c1805f0cce110c61e8a7d052234aa221cca918ae110c642419f833e069223ac33d047a092c12486ae88d707dc0d28383067a003418291f3026a050448f83fc870707dc006824b195e22541c144618db2123a22ec38d1a2110e6251843884bb0a8412e443998620b04215c35d0cc5087ea0d94c3043e0f5a1fcc5111ff50f2621e8005101e20f42ea8863102e248c89b85be87471b648094383993632bc63b8c850db20dc62bf85ca86bb4b046a6433b84de09c42b64305875e092c11e82490c560c142f143158c3e352217bc4db07264442177c399125214b202fc21d00bd0bae4b3889111f622ec4958df312990b0636c81ec855304d415341f7849600d20facd05142e18cc29b8ce083db3d3c0dec60122ae176c6a7419594fa18c453d405f9326277c4bb805f141d05b6388870d187d02d62ac8b7b24a102860db81f703f21c92006c3af0496003202cd003242100360de83a9001a183c19e80a1016a01640ca802702d906560ca813502820ec437f833d033e00bc135419f8dfe0cf40b28030832b0f940ca4059876202d4050800d0c1e064c37f833d032a067c1248937200601620cfc6ff067a065449b82f6832b08dc15341938032099205ac0b50142003430781ed0762067c2988193097e46ec15490fd03ea0654a21821a8327) (ReplayFast.packedGroup 6 0x4cbc5b7420b90962b2a01bc389006d0826385844081bf09bc92440cf86fe2df45bc870b019e0432027cb8b01be013a0cfc1c9033d07fe1c4856082f744240bd830701f107de146875083eb17b41c7404f880a013a0d6c611035a013c1e3410b8c224afc5af810b108507ae07d84ca82f700540bd41ad8bf206b20f2c4db0b45078e0168372802f3df400b41dd8be614720edc4dd09cd06ae06181aa807300e482441cf8dfa200a06ac0d5059507165bb8405170906b620283c6834f4fc492741839112136c1c7417586960bf20b8c3491505053e1bf8b5a81eb053c0e786d7107a20841bf8b6f01ea2d820b4c70b0e1a32aa0b0c2e5150501b637c834329f64d3c03684ad0b56136c98d851f24d602d42f48415224644441ed855681c7372c071404f8dae013c42187090d664e02027c7e3009d057e37286e30ad105762a6818e82b3177c255415790ce14020a7d4cb222a448c1f78398829b10342804145992614e463c40f389b603cc28f413583b600c436984330a5d038e8de84d90a92038c1094045831e528402292d2819b1534066410d8dae1b848cd41018e222ab207acb6727262db2079c8a30a3503be1bf847a81d3084410c81ee819f0f740b840cb88ae10d42f084a10295013e027880e817f05bc19540bd84f22352059c015001a2b3c29a8ad881530e1c006849e808f00540068988807732c40478b1a806f0e1c4c1402586320ba200ac3b107520052010c00d25d500560108673003e1be419e800d002a008601a801f067a02a4010802501f219f401b866522821344270805b067e251449e8191031214c408c861d120100de2ca854d095100961d780350076016c00f80a904f21be40108025006e011c19e914104a60a7c33e84d101de23e449e80cb023202fa01bc00d029d00961d78357007602a400f8021067a003423e867d019e071401d80a9003e0cf4010805b08fa1be407486210cfa033c012894509a21a1c13d8f17001a0ca410b81b70c1602cc20080bd05f6062429883b703fe0d7c3b683c117da464c0798013006e0c6461081ad0d3103ce19480f3006e060c0ac8b1a81e7251454186e5070e2b1a067c4df09ba00d4067820e81d300ec30d80a881671794059860a819f043427940bf8b12069c30e8a830dca24ba05ac36305e902ce303805880430084054801f016600d437c833d0bca10a41298144816700d400f803b0152008419e914100b60cfc06280bb043603bc30d816110ed02a6006803b014308a49bd4087856a0572010c3570041015ea34836a8077007c37c84e88073003482a402187520ebc0108673003e008433d86f9067a0772010c021006900a631f8a84804302cc0108029014200ec01480b3004219f407a800d003e094c12f8b7b043a00e4043802d022a02d44e6897312aa028c02b80c3017e119c0548eed0026275a054c6090905021e05986cf004200ec33e80f5003e094c37c833d09d6016417885870912008201dc029043a003419480390076487c043865115da362c75a8ed5114a487c13383188143465c1414087801a090c00f86f9067a01069bd836c8077008401c8509081e00d2014c0b30072008400f81e503921ecc2cc81010cfa1a246d5803501ea00ec012c025005213aa01dc2d7008209cc2eb4021875e00d401d8673019e02a490f821d007202cc00687d504a6008414180870176255403980e8804300ec33e8945019e02a4006801f06521f5490f8039004200dc18c814c8043251410e86f900422a0c37280a112aa295a054c0b304a602a426d84df03721374067821d0072003410780bb00e6055c4aa80e9a4a221ba067c03b0ce603cc39487d503d600ec33e800d003e0ca401c81e5128a1be405080e9026a057c18c8e451aea3844744871303861e6c06740e9816600ec33e801f0df2072401c81e5128a134419e86d700420db402d87b3001e15dc4288a831ee61b9407489db0abd03ce01d86730d0e00e405984dd09be083c05d816880770ebc01c801f0df20cf4006817501e600ec00a921f043a194457694891b16099c0f1403b803e1be419e800d0076005633d8014807702cc26d84df037203cc0ba821d007207ac006834f0652194457687d502ae3b5472c8ec91d323ad470d803b05a608220bac01f0df205d419e867b03bb003400a41c58aba13b20bac01f0df202cc36781c9007207ac19e800d0f660d6c33481c5060500e62ab83af006a040433e81f50166040433e801f007207742aa84df09e605d20eec01f020219f401c855509e612020e2cf9b06d9040601a80f38166007c37c8243067a00341b681dd04fd039e2e382d7079a1c9200ac01506d902ce0598034817f02fc95d40b3803e0cf437c86d5001a45042f5937b044e007c19e86f90daa02cc281921f075e450400686050c0e094c0fb8067045a082c33d81c5064e03cc080848b01ce008413341c5843a1aac4588057038a1f22116c97d07122b02113c0b3003e0cf437c86d50bd64504006850326f6179c00f81e5128a1be405081c9075e00341a7860503ee1ca4105867b0cf211343ea84f301ce035c01084c528e20f0c168420b865250646e78ebd1daa099c14482e883ef003412f41f581ea1552059c01f067a1be436a8607016507ae1d783a9003e1be419e8f1706d9074e2a59106822304444c38ad70a762b8a0e6c6530946)) (q (ReplayFast.packedGroup 6 0x205c9df8011075a17e400680811efa3c3c65185db16e6305465788950841020609c82110a0d00262fc80350011005e5918b39165602045814009875a005c085811f001a04e41f285f9001204d40899277250d04d661884b68013048c787811302721b3c7be85a9001a49dc2458135098607bc10680091e1607f209ac6130ad9048e26f86d30d96058a08fcc31027212dc283411384de1a6a081c1030da904366aa845d187d042e09c8011075a09f425b9110820b43c422b83e8820717d41334017845a005a078c16d1ea1005e008800d0bf2037c32f85a51ea2176c20080171e1e328a06fc13901b30844888408b8a264472008c08b0032009c00885f904ae022c0069502815f0d4411b40ad8db208d2054c2a1008d022e04580a926b2022e00880af0116003407c80130159033e37f83bb04f204d2056c5f9015a40d2059c0cf16d902bea1780110bf2022c00980a704b602b6964853102e5029e1a280de81370ec42a780b921fa03a4078408b814e0034045809b070e13c204dc0a7001a0e1c044801500262a0c308871107522ab2045c0a70112005400983a9027e022c05c809a8117029c09f8089002a004c96481450e16022a053c25d285e02cc05680a7002202bc05bc54f097e142c87e92b50432052c05b8277076902be057815f00260d243848843002202b436c82cf0802036414686f9076a4d3c11093a081b30d24057815f014e004400985f9222204f412d8f150456098c2d640af816602b405380130db21bf413a864b0ce61cf402780af0a620a241468842816750bc05380b30a9e142c13780d301b103d62a7850b04de0d1422340d98a9e0dfc5b880f50802036207ac5f90a02219c1db8b6d1f42044a06cc01106fe2dc44fb831701b1034e2a7850b04de0d1446a40b381660d240098102816702b405386fd04ea1cf4057834900260dfc0598a830dca5352059c241299a047a057c4db043602bc9a3870507b502be26d821b03760d0c24e40ad8026012c08640a78026029c056800d0bf24b24059870b070e0be47a840ad814e004c2fc80ef035a0a92053c0110bf2029c2a780ad001a04fc9ed8508815b0044053854f0bf20844280850909ba0f6c114869a814f004400985f9038a005404483a9027e041404dcc3101172a0c9e98f508113005400682ca80230ebc00840858dfa0b541b5404f83b61bf4027403f807e41c407d848a8107029c041401180224932027c4fb241e09e42854011a85e013c37e82750e7a0224008816706ce52b418580fd018a08b41eb4011876602140278275002617e4045809b0022064c128829d015e0a7a008c08b04ea02242a7822d03b6092447380c5018e0eac1eb80108117055c1424085845a042a027c00b285e0ecc009820f01a602240278321109a091411d86ab097a17e42a783ab0cea092c1168fee809f0ecca17804f01ea021404588c1090e10042578281015a0e8207ac04f002603d40778103845a0a2442188130502485c1d040e783921be4073409b8982026c18f810281eb0914069854f03b608ec12740d985020e8493d844481631a6c280404f81a617e411d8245009e153c07a80b10a021b2c3698281055203641d0404f8bf200d402740f581a6004c36c854f03b2041c1278501026210041a583f30c06205c40a80f5024601a40b4883882471b642fc8675048220f207ac6f907020d0c09180f481a7002c0e2408387ae530c069808284cf09a413382710e7902ce1c380b281130ebc04442cb8dc21b941c38ad881130224a1740f78bf2195a044c00b0111037613a86ff0a9a0d9ca568f0f0a5203dc2ca80dd02f90aa61bf8112854f1684966408987660222057d07b015d0226006808926b10a860098610853f03bc14488430db24a8c0b0429d802603bc14488430db203442b283670d360554146c241101d0a261bf92be84a309d412886870d120b5c06b831b0136040a142c00d04b909ce1bf8fed257d099606880d30d29077e0ef933e81130034044825d8026083e07792c881130034107864b02ae08b408582490112022c06380c920f909262a781db044f09d437e873d01f9042e009834907560dfc085421b89b61d8c38283db08d9055e13a800d002617e410d810d0a9e089c06280c7075602c41eb8156844f091411d82750dfa1cf400680130bf203f40ec8501268e100433a824884370034009932f0cfa16b2107c5f90c9e083c11391bb097e153c05585d703560f0410d83d4844f083c2fc864f001a057c009834906fe1c2442187f5044e0994150825c84cb0eac139425d801a004c1568f1516de09741d58264844f004c00683ab0cda089a139c8891196220c46788c31eee2332135c40908aa0ffa134c1d904ce0d1c098887300f9099e0ec80310b76102422a916309c5099611d83db03120d9c227941a84bb0774204845505c61222128c3cf06cd083e2fc800d002608ec12281c50a9e0eac33a824b06fe083a125c54f0b6a0b844748501026251fc058838a838b004c086c3492591033e38594ef07ba0432027c00d0026033c0e2870b06fe013a0e2c5a51ea2176c1bf81c484933d44120c70b0e1e2c5204ec09d257908f612d822b209908de115825a846b20e45c385a4846711442508482845b17e401a422796b62a0a10dd1bb01d243f210bc12706a5084e22b865302b5084682b9314841f) (q (ReplayFast.packedGroup 6 0x18bc7a8406191d2137407e40398012004401c80f50bf2012c069854f0a1609bc0308119001a0014327808d056201c405883670d36100404b865f0159025ea798173073603c2046c54f0a16034c053808d034e0bfa046c30d0bf200142a79123080248f465640398bf200d40088009007200342fc854f000a023432f8166811b0844891403980c204f437e85f91e1e00e2030c54f0a12048c4744045801a0842015c00d0055005e09e83db05aa0592004c0170012027c0228061002202341168dcb00220eac098810309b60674a04408d811a19b46e58096813f17e401a80110012005c02280610d1602346e585f9006a025e1d581e50205023609880fc80c3002400b8045027a04c41dd8069027217e401a806080d31bf41a1823b0a49018600886d904ea1bf4787806103460f2c63b406181e603440cd4045845a005c03483e5008a01848888507250e137c04f8113006101860308045002e0364200801127160b02022c06907ca005c03080d9008a0c84004801101be104416a83ab011a16a40d1823b00620764133807d025a06dc1b281f11d49023626d8097030501a600b806101b20114004801100d2042c9c5808c80d3005c03080d9008a00240088069021744441d581038cbe1b6463b8caf14c232141458c1480d317e49ec9057048a0ff4018834b00d207940d1827d0db22144781871d195d036619086fd04ea192c39e8e3301fa01c41f284c880c3005c03080d901bf0f9428384df01f90366008801700c20eac13e85f907ca089c00284b6812f1b240814061802e01840228011098e17e4002864f012e10048888162815f197c04040978db20eac13e8081a9d6328a030c0110db2018432f883d102e020409a85f908020e9a040c0610022002408f86d901023c3c32f81a30a0a14c465785cb0dd629c44388cfc810309d400b85ed00221b64030865f107a205c2fc8401048a106c1f694bd0c5e180a030c01104ea005c36c85f922221004030938b107a205c1d3406189b60eac340819a802f17e401a80d90012003400886d9015e372c0b680810b52197c00b8119027a025c41e88170216072c030840108123d4431780de8217197c36c88511e0620e43ce81a302160d4c21286b90b96311204bc017027a0464008816d01b200240578dcb0102197c0f081570cde025c1ed81d904d5025e006826f0aca07bc1df807100570ac431780ac802f00440b680d9001202bc6e580810346197c2d4800d0db200ac42888571e06203442a80170396023428484830a62438a046c6d9107a205c0d640178db2197c42b880d10a23c0c41e8799102e0f940d1810d002e455c2008509250e14c404685c107c60b6a015c01102da036400480af1b9602040d1865f001a1b642fc8157012e00ac26886cb044207bc11e8325098610fc355862f09f216942ed8d2a8057055c00480af1b96020400685070a0614c411783430022068c32f800d0bf21b5436f9315045600ac1378565036a0edc0aa4097882206ec365822103de130c04b848a82af00240ab41558db2215c8cd880d19222e6c543412d858601f2040c0d902da004400480af1b9600340ba813d0326055409680810a4210242298bad0911055636c800d271620f440b8131027a046426d81d104de06b48918185015a0d9c317831d02a906b620081bc8327136c0f0818282eb136c06c8011001202bc6e586d90bf2444420081750d92060c9c581ec8103003498d812d006214841378565010252342b5814a830743c403190ff0a4207e40f4417589b606ec1f282d51b96147c1b6826f04e200c42fb931b04d105b606c8011001202bc006816d02ea04642fc865f000a02b20bac011001203640b680af1b961b642fc865f034600147a8883d0802205c2848531226e29f44388d3a82db02bc0b68173023200342fc8005271602b20b9c1e1019505b626d85f90a0e10040028f5102d31c2c6574157801a0ed206cc22d01b1051665a8cb9183229947bb8cb68273029c3a8843307b502b636c883d102e44dc0568bb081b30024008813901b2055c03381691b9605120b4cdcb09b6046436c85f910ae1de44068c9102d2448c298847914c105a626d8131027a13fc82b8175069619d40d7937682cf169c6514157826204f400685f9023e192c1dd88e7005e096a06cc0110012003405780d9028a011605384d90a96074c0f18044828b1b6432f88511e0620f43cc8c9118ee32bc62b8a6116261c6c04783dd05b503662fc80d8827300240088139028a055a0b1c5a90346144c77741578bf2001409e800d1b96096c5df826f10c60d9c63b8c91224e32ba0a2c131027a04642fc800d0db2047c1dd81450cbe068c12d802f068a239c7f3862f076e169405686b510b22ee20a2c4db03064d1c1da4139898e002400885f9001a1b6410887d503a644442d481a30cbe20f440b8135000a193c3018eef1c3a44dc2388cbe826b3c3c283411f8a9605f2085cbb9174e2e541c68b5c815f09d40068a950769020626d851a80130ecc11680090022020464881391efa02bc0d1865f190a04e41f2862f1efa1b6441e8be310a2205c4048f73277e13e421f80df0a1214c432d40df801a17e4200822f262a239c1158669037902be00686d90bf244441d68377015e1004117827d0dfa018c0f640818022003409c86d90bf2037c32f883d10a2) (ReplayFast.packedGroup 6 0x17e2fc805c809b09f436c80eb009a0a54046866b070a02bc78940538186005400285f900a6157402f910901f20084114805b025e0ea407e405f818600f4997805f0752037e00880c3002a001413e8be310c619ac06f405f8186004400a83a900bd03c651b8b2d16722c8c58d912f1605017e13e8be30b4a218c2ed8d3b1aa2342c1c68c3c80a7030c1d8803d01e61bfc34b80c3002a0cf400280110db203dc07883a904fa014c42885a500be1e9436184e1070a289c4bb89c104da2812029c98714662b34090805281e3145499780f082030e1451040f78022030c00a8005075209f407685a50bb60e1450e40ed8b4e2bba029c27d0db2261c45288a711522b8c57a8a33151a2b3455583bd066a150402986991a4621c424980ed080a0c3c0cb87d881e7030c1d880c3002a001400880eb01e62efc4318385144e283c4fd838d138103ce1d480c281d7229436c8ae315ea04442118ad6809b1b64026808d070a289c50789771382081c1de83110d3102361c28992809b22945718af5015a044456b82b7155500f60618005009a02341d8803c81a72bcc1c28a24811b0ebc88480f9060e1bfc19e80150752530c78b941b011a09e49e483fb025e216a046c0eb000500f600285f90256030c1d7804d01860d5c0028329002200942fc821d0dfe030c00a833d0db20d641d4827d04c2034c306805f1ea22efc38984e10f3606e407b8ea71c8e3a2c45287cb02ee02340df803c81a70ca4012865101a5013600285f90256030c1d880c3075e0132069c21d01a63a9c33385b881e328841c28af0809b030c1ab80110bf20014012832901e201340618015067a0ea407980f50086235407ec27b297d03d681a88d481e7030c19580f081bf043425a404d8dfa00142fc801101860cf400a821d06da016c81a827b009201341d480df262222145078977040e37fa078c5f9000a0ca400880250186005436c86511aee21442d28f030bb634ec6a88d0b071a0ea460a40df8dfa0bec06140d99866069461380611889034e10e83df1d4d030e0088b7306f600140088ac0805300a451940b7871a2aaa058c27d0db228cc5558af515ae0a2c56d409399ce049c53e403d905e1e3418993650d420b6c01e80930e8e05ac14d40af8cfe2702029d1930d82014a056c6e90dd62b52055c33d07d5025e3858100802f3d442d285db002d02365968993040628da034c0c308a212e40a540458dd60dc2005d30b16dd00264c9837d15f100160069359000a004448f4005845a01a41d5808d00d20d0c0058009001a004400280450a9a43ec2e6839b0b2612f42e7404596e6319c02286d90bf202ac25185fb07c232bc0338c770a62225404e404580ce059a002c08d002217e400286d9008a32b2046c06925720edc00580dd00221b6403388511e0632bc63b86eb0e3101a62fc803500d2004436c827d182a32bc65183bd22fd01a62fc80350022002c06e8c77002230540088caf0dd609f436c8ea0805720b49c7400b845a025c005802b012e023403480a7001a004436c85f91946176c0338b73195e1ba438988390f461f9405692ed0a6204ca056c6d925cd02ae65185db0db2019c809408d8dfe09d4325839e80d30024034402b80560024046409d89a64ce424b408d802217e46568005011a002c04e409f8e1646a204ec6d9008b019c1fa402b84ea01140158011012e0d9c92494ad1e1e0ccc0058cad076e1bf4200800d0db217e4a1e803500ce2dcc6488c151626513418b87411c02081c6548a6103ba08cc0fa84cd0139025e0048011011b1b642fc9289006a324463b8caf00c31bac2be870b27324d12022c011008a01840338427194501a60088c6680c300240088c6700121b64033883d1072205c3f293070a6205f49444045802232b201cc70b0a3100ae2fc80090022128c20b84c70a2635f436c8039005614c415f8c668073193c0028ee2805f35fc7a8402b898e105c0be84a32512144c770401798a2101463040098012153c0068017009600ac285823b016d00ae00480170022012c055854f0bf207dc01c83ab0cea0114015827104ea01a445a85770db232bc44a85ca80570c842fc802b04760ac4037802f020d011625e81aa805717e4015802f00c100ae32583ab015609f4190823b048a041c08c802a807300242a7804504de00e426e81d907b601bc0c7403980720022034c5b328e2035a022c5f90a9e003434d82110a0100e62a780390a0100be0fb80ab0096153c03881810ba2175c1b381fb097a00bc2d940398bf2011200bc0090072005c2a7823b0a15005e00b80090df2153c15c8599039201a4138809e80d300242a780170df20ae42cc85f90072018404081c9063601a432782b0810306040f585d680d3002401c801700c204f400886f90a9e16140e482b90b320c6c34494cd01ae16740388e330c5e08ec0ec84b70a01018647484df00c1005e0088009007201a42a786d90bf20ecc002864f010204f4098801703b2023428084010696025c05782710a9e19d41d281af0b1a027e2e680d6812f153c2fc82b100e20d9c017865f1ea100be33a83a50b1a0e6a00bc02f20ae502c00b408d8bf2001436c81d90a0210041a580af0cea0e940d7858d063502062a786d923b6142432f8401010101a62a785f90dfa09d427d873d00c204f4034827d1e1e14042378401297a)))) (q (q (ReplayFast.packedGroup 6 0x19c64d801b19464d64017866d1952177c41e88210082305403683ad269e013c530857710e1010615a865c805f000c64d8c770dba008c65780610a620104944402796e600bc02a86dd162632b40168ca300e20a5c60a8317004e05646544027995a019c173859b004e022a038ccaf1626019c01780550dba328c3748071195201e460a83430a1e43ea03cc5df0dba12aa038c2e70bce32bc65186e9195a172c04f857b0a26190c642402f96e61b7403e8071162632b40339359062e1c4c017879b1946533433e82af182900be6568b1300ce246448e8c770dba00bc9448c67092e01e40939379182900be37c802f02fe3052017cb130dba019c656883d10420b64654802f0a261a7a03ec03500e101e626985330dde1c4404e8497232604a408e840709621a7a038cc77195e2dcc2be86eb0dba172a02ac00319350046326823f0bce004402a405d8c9a0c2202ac64d047e166ca0a83952111006e37e8bff0c8e015437e8bff0c8e07040289302802f0124942400780ba193411f84e1002e0d0c00390fb0bd2006c22585730362062a00dc87d28cd005e00d86dd10a220e4781879d002e08fc01186ff049a02d40388333150e085c67740718c9a08fc27086ff016a0d8c01883330c160fb41a9910b26fe024a02ec64d047e179c2cd9089049a47c41988395068618da02ac2750381014e18a8d490bbe0f12027c5310cf62dec94483d30cf20efc06b880b00e20d7c0c840418c9a08fc12681d5006207641ed83d100f900f6374912c805f179c0178649059900be03f802e806702946e5402f8bce103c11f824d03b20cbc13583da805b192418440278bde062a00ec6fd0c92179413a81d70c59006e13e865f27160d0c2f391f08033076c15594b6802f006c01684e501060e42008c343000f182c0288148800b102c20982d4800717e400280c30006009c00c8c248007030c01e800702f6030c1d78003000e00f40618005002200742fc8017002a4e2c36c8357005e4f6ca4b84a30746046c2ee81e6805f0d5c1d4809b097e1574965848b007e012407080550109007600b85f9025611fa00bc66b0bf2157413086fd067a17b436a83a90c46005c1ad801d083e17e432b84a3025600ba00ec0b90a9e0b742e7401788ae13ac2a78657009d000e06183af01860d5c2fc8005018600541d480030022028400b80c1003a421432990711b79005e13293c28007030c003803d000a00440018671002a0ea4050827d0bf23d7c05586cb11d200cc02480510832017400b40338bf209842ae83fd071603a4337805d0052018c00b402983be117a001c011000a030c00a83b10752028432c85f904c22bb432880250652014c7238dbd0e66010c7098259246e0ff411280031d7e0c2c0688ecf03660dbc745401d80662a32003c0c30762030c1d78029000e1bf401e80c3067a001400886d90bf201041d493c9011a126c130807904460074058804900a2021c270858b039e14ba058c33d1bde235200ec98714662bc45668aab003a080409082b5293644647184079800a030c19e8011011a00541d4827d0db217b48f8801d0cd6034c31f939680830cf41a0402981860ec406183af0022030c00a80292716001c37e803d067a00142fc804100e6040402f826106da025413d9035009201e4245841904a9021e02f8101250e01e69b6804c80e7261c0398a328083004400280070dfa030c00a85f9075212cc07b80b08053030c1d880c3075e17e4008800501860cf400386fd0bda0db413c80410daa134400a86d9075219ac13e80d3004a1ca4407882f0d3a00a40cc863f02a2261a020c5ed0daa076428f84df075e05041d481b90cd6016c0248025065204ac32b8dc51d16391c7098179038625da00ec98714662b6c5558acd04020484148400781860cf400386ff0bf2001403c801d008101e66f7836c80bf0e144f5403395ea02b457880331555001e00383570185001e061800500220ea41d7808d00be001c03c932f020101e65788087155501ce56b83791599001e008800501860ebc2fc83a9007a0054029807900e602dc1148671019e155435180070e520a1a067c3672836530c2e940b784ae012402884190aaa1ca40e6407981860cf400285f9075e0ea400a80b7003a08a403c86531b7a52141b340b784ae014428386cb008101ce3288329016e00741148dbd0bc201ca05bc257008602be9bd8dbc80a709f4076403d81860ebc01e404d870a277a01ec0c3067a005400285f900a6013401e910901f20c1c1d483d72986506c78b8927054e0174067813b10b500f606183b100a600f405780eb075200440618015000a1b6413e80df01e22f8c38980d910c61e6ca4f829515c602dc57a40eb8bf2001401e8053015e157437e801101860ec400a833d0db20ea4259827d0cd603d42d481a301620124028804305320a541478851250e37246df8dc31ee605149b5827b26de0fda05bc0b715ad013606183b1007a014c0088005011a030c00a86d900be01341d4849b0cd609f4a3e87130f3603ac10e8987114a28cc5668aab15e2048415a8e30809b004402686ff000a0234061833d002a17e428a84b307524e2c36c88510f4a03cc07bc38513ad03ce57a8a3315562bc42488ada809b030c1d880050022030c00a83a9009903ae14a83851382527c510408d811a2a32057c00500a6) (ReplayFast.packedGroup 6 0x43a00cc3af001a0ca41d4872904be19540128013008e479c00c8e591b9e21040bc8f03130a505c4bd40258caa1ca4194802528323b52015c5550a620044000800b04a6090c1d48015075e003419784650c0e1824207802b26f611cc00685310752005401b80470e1604da01bd37b0faa097c01b8039246a17245608385022d00e61fc9084806f36f4560402b84be0ca40578097026e2b02008c011000200ac01ac00d08050046000800b002a00ac008855080630224541401184a6090c1d4800d03b20042015c001001601ac006855304be003c21d402385323732005c001075e000c000800d004e008c0058015075200ac0188387041210f453d8d451a9a341461c83110892014c65d821311363492018c20915a62bac5748acb015a004c23140238016000400a8023001a0ea409f83af0056026c9ed94968057000c013802b070e00be53d8d4d1a0a0d7469c83110e36081c3de402b95a62b7c5188aeb15d22aa4572857d040e14e41de803c801700041d7800a80333b541498dce801700040068aed002a008c001800b004e006408c813b005e40d40558367070e1b7c1db8d4d0056352a00cc00d0006005401183a9003200c4201855d00060ca43288531259600d46de803f20e20d9c060821e806b08245768aeb15d202b45414031800600541d48209003200341308027065219445768023231240d47cd805b009216bc070835d036600b60448b4b09ee024200cc43d002a00340168387003100be5698aeb04162ba2013ca8b070e2cba005c001067a008c09f800d04c20ea41948651002a000c00588e9292e1b2c04a805106d2513403b8dbd1571002e0008023027e0ea400683290ca2005400180270d96140c28380511bde00b46de8187001500b65698a8b15be2bac5748ae515ce15f424c4027800200340554023801a000c00dc03715d20e1450b40199a72353401c8d048023004400540018002516a008c44f04fe1352003c2d5000d001620580050826001a005c1890ab6016ca268366800f00c402b873c8003000412380030f2900060039359004e15341ec9359004e001c2a68001000603742e6800b0462078c00880230c310046053854d002204ca005c007004e4d642a6800b0036001c9ac80270a9a029c09980dd005d004606680188017001c013935901ba15340f1800b0021009ea2d801126b20004003824d047e0074077801306fe019c1f3401d8a9e093c0ec814c8023009c000c00128b5002602480a280030154004802d0012001c00083b926b1000602a801d0c9a08fc0048011000e008c071857500021534017c0cd03c6006200ec00700aa00249ac80a70a9a03340f1800b0032006e10a8191031a0af4040401980ca153492a815d00de00c41a683ed055a182a005c0a700ca1534005818f0322085492a400b80de00c415681f28013015400380090032006c0054019839219e433d80d7077e1314405400b80aa0024005800700464d6400c8b7300464ac46338b13005e00746578ca307be4602017c0230c9a4ac42f391170eb60acc0b48c5700f6298200ed2b11626315c5308ca9220a1de49d340198c9a10dc0ad80e908ae04940ef400980aa00745b98cad00124d64005800700aa4ac400c802f075a328c0338851103a2c4c0338c1505b232a43d8862f272d00be6518035075a0854017859d28be31dc60a8ca90dde0cdc8ea4035842a00bc1d686f9033e179c2f7809909824ab47c682d500b21b5408a8108805f1be401a401980121be40bf83b48013002c0038055195a328c63b92b11b3a2c4c004801900ce32bc8cd83bd008100660338caf18ce298462b871323361dec1ef910480132c4c6ce92b1003232bc63384d3008a321400483ad1952177c0338c15104e00ba020c3ad182900666ce8067195e319c53084d308d2172c34f85310d2100262f3845700c604141f480d50352044c1634001926a002442e81470c8a0002005c055000e002c326824d047e0754127935880172dcc003805500321bf413a86490bca07040e3920f049a450484483390a024d1c19981190a9e050c1a982a30012002c3cf82b50f323bca00cc6dd000e015402086f926b2153c025859700320ae42bb8cad1946315c63b8067162629846428713011e135c15d879b21ae13e40ca8ca88083001c02a93590a9e00640258caf0dba1c2c5308b13195a315c18b8448806b161407381a08067179c0654001811e1f54000402f982a0b646544007a8b600bc2de8006805f001c0098033005e19ec020867907a619cc1df80d7006a202c0339359074203fc07d86e316960642020c033005e001c3398040805f001c027802f005a0e84371828100ce004c36b880f150620bc2989431003208e4152404f80661be400380130dae00bc02794cd04ea19242f2867d029e483c14081f3054a12c48d4404f800e01060af801300ce05c2019c007005e0104027805d0022004c9ac83a100661b8ca188160809f00bc0208007009e004c011834900362d945ba8a3d0e5e15f4267404f86fe001a020c00706fe2dd4020802f000e0dfc01680b30501010600380130dae019c1a48272805f001c013c0030c31001e6488027005e001c02a801116262dcc65482970dba0b1460a4007805e009c02a805d16e632bc65186dd26b21ba401985cb000e15ec642402f96e61b7401380031626)) (q (ReplayFast.packedGroup 4 0x3bc40118582801700041d78001000e002c002833d11aa04ec00690348017000400a8001067a001446a8001000e002c00683af075200146f7805b1e2e012407e800d075e09841d883a9002203840d98003004e08241948657025616bc016835c8023000c00683af004e0ea41048011002608140184011805e2ba2005c001000e00341d7833d0752001437e8003004e0824194855d01ea012402880430a12141c29886cf0cae04ac90780fd1e2e16bc018835c800f000c000800d0035001600083b1000a0d5c00040058002006401a8001001600540088019000e00141218253001a0ebc1d48017070e000400580150022006400380050486094c00683af075214c400b8013012e00c200bc7d5003a2b0400b8b130db609f462b803714c1005e677827d14d632c4a278b1b00760c442248d61290a357a002c25304860ea41d7800d26f6005c3048005085a15d436580e50259005ea47841901b6005c07280690bde00a2003c0110032002c000824304a600741d48015001a195400387b10d15001e0058001001a195400a824304a60ebc1d481f3085a001c365868b00660284096401980220004005825304860ebc01583610032009401cc0010e5202a4000800d07520054046827d00e6017c02686db070a25dc01bc3110891009695a90fd250a) (q (ReplayFast.packedGroup 3 0xcf40048bff00a2090c17a8677075e00540069141072e01d4164873d06d604541d883a900b65134a0d94c301fa028c44285550ba2487c4aa81ff12ed000e0028001067a002c05e80030002003400d812f075e1572005c00500020cf446a80030002003400283a9002a006c02d80fd06550026000835700020054000833d000a235400480050dfa000419e83a900b603f41b54009801600240028001067a179437e836d04f61b54129824303b20ea42aa836b2836530c2e840098002002c19e80050bca1bf436a82830b52094c12181d9243e154c1b6805b07520ec41d783590072186c216836b022a003ca2689ef0012) (ReplayFast.packedGroup 2 0x3000a0004a034005800244ca001c01f0003000400189570001000e0018015017d000e00680010192031c06280bb23ee0d9c00a816e80030014001800102a6000c000833d000a4f24003910901f209e409783a9002a016c07e4005800600840004003800a1bf400185e50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35015 : (runProg 6 (evenMask 217) (s35015,get4 s35015 0) p35015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h64 h75 h82 h94 h96 h100 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s35015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z770 32),Z4877,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,(R Z5508 u124 124),Z1712,Z1712⟩,⟨(R (R Z2585 u18 18) u54 54),Z6937,(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z967,(R Z5052 u124 124),Z967,Z967⟩,⟨Z1963,(R (R Z5683 u36 36) u100 100),Z1963,Z1963⟩,⟨(R u119 Z2864 119),Z7305,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4476 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z5229,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5802,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R Z3069 u124 124)⟩,⟨⟨Z583,Z4761,Z583,Z583⟩,⟨(R u28 Z1409 28),Z5375,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2418,Z6639,Z2418,Z2418⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z809 u96 96),(R Z4899 u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1764 u100 100),(R Z5549 u124 124),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u119 Z2652 119),(R Z7049 u75 75),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z293,Z4172,Z293,Z293⟩,⟨(R u82 Z1000 82),Z5087,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5699 u36 36) u100 100),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7428,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4512 u36 36) u100 100),Z453,Z453⟩,⟨Z1221,Z5282,Z1221,Z1221⟩,⟨Z2226,Z5823,Z2226,Z2226⟩,(R u119 Z3255 119)⟩,⟨⟨Z626,Z4792,Z626,Z626⟩,⟨(R u94 Z1481 94),(R Z5395 u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2440,Z6733,Z2440,Z2440⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z897 82),Z4944,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1873,Z5583,Z1873,Z1873⟩,⟨Z2681,Z7114,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z321 71),Z4256,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1058,(R (R (R Z5136 u36 36) u100 100) u124 124),Z1058,Z1058⟩,⟨Z2071,(R Z5748 u124 124),Z2071,Z2071⟩,⟨(R u57 Z2945 57),Z7654,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z486,Z4612,Z486,Z486⟩,⟨(R u121 Z1271 121),Z5317,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,(R Z5852 u124 124),Z2255,Z2255⟩,Z3357⟩,⟨⟨Z654,(R Z4824 u124 124),Z654,Z654⟩,⟨Z1566,Z5424,Z1566,Z1566⟩,⟨(R (R Z2477 u46 46) u64 64),Z6816,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z924,(R (R (R Z5000 u36 36) u100 100) u124 124),Z924,Z924⟩,⟨Z1920,(R (R Z5667 u36 36) u100 100),Z1920,Z1920⟩,⟨(R u119 Z2757 119),(R Z7200 u75 75),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4324 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z5174,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u121 Z2121 121),(R Z5777 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3019 57),Z7808,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z547,(R Z4704 u124 124),Z547,Z547⟩,⟨Z1358,(R (R Z5352 u36 36) u100 100),Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z6065,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3425⟩,⟨⟨(R u7 Z710 7),Z4860,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 Z1614 32),(R Z5462 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2521 57),Z6894,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z777 32),Z4883,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1743,(R (R Z5524 u36 36) u100 100),Z1743,Z1743⟩,⟨(R u82 Z2602 82),Z6969,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4084,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,(R (R Z5061 u36 36) u100 100),Z976,Z976⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5687 u36 36) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u119 Z2869 119),Z7349,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4488 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5250 u36 36) u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5808,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4767,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5380 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2426,Z6691,Z2426,Z2426⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4905,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1788 u36 36),Z5560,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u119 Z2658 119),Z7059,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z298,(R Z4183 u124 124),Z298,Z298⟩,⟨(R u82 Z1008 82),Z5109,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u71 Z2021 71),(R (R (R Z5703 u36 36) u100 100) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2923,Z7457,Z2923,Z2923⟩⟩,⟨⟨Z460,Z4542,Z460,Z460⟩,⟨(R Z1230 u96 96),Z5287,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2238 u75 75),Z5829,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3318⟩,⟨⟨Z635,(R Z4797 u124 124),Z635,Z635⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5402,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2448,Z6746,Z2448,Z2448⟩,Z3593⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3862,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z904 82),(R Z4950 u124 124),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1894,(R (R Z5654 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2696,Z7141,Z2696,Z2696⟩⟩,⟨⟨(R u71 Z326 71),Z4276,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1072,Z5150,Z1072,Z1072⟩,⟨(R Z2078 u100 100),Z5757,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2955 121),Z7683,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z490,Z4636,Z490,Z490⟩,⟨(R u121 Z1279 121),Z5321,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2269,(R Z5858 u124 124),Z2269,Z2269⟩,Z3376⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4840 u36 36) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1592,(R (R Z5443 u36 36) u100 100),Z1592,Z1592⟩,⟨Z2487,Z6860,Z2487,Z2487⟩,Z3647⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3885,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z941,Z5015,Z941,Z941⟩,⟨Z1924,(R (R Z5671 u36 36) u100 100),Z1924,Z1924⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7246 u75 75),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4364 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z5181 u124 124),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u121 Z2128 121),Z5782,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3029 57),Z7838,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z551,Z4720,Z551,Z551⟩,⟨(R Z1389 u92 92),(R (R Z5356 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2334,Z6163,Z2334,Z2334⟩,Z3443⟩,⟨⟨(R u7 Z720 7),Z4865,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5479 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6898,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z791,Z4888,Z791,Z791⟩,⟨Z1756,(R (R Z5528 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2623,Z6988,Z2623,Z2623⟩⟩,⟨⟨Z268,(R Z4116 u124 124),Z268,Z268⟩,⟨Z980,Z5074,Z980,Z980⟩,⟨(R u7 Z1984 7),(R (R (R Z5691 u36 36) u100 100) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2875 119),Z7375,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4494 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1193 32),(R (R Z5255 u36 36) u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2198,(R Z5812 u124 124),Z2198,Z2198⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4777,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1464,Z5385,Z1464,Z1464⟩,⟨Z2431,Z6716,Z2431,Z2431⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4915,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,Z5565,Z1802,Z1802⟩,⟨Z2667,Z7070,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z308 7),Z4216,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1021 u92 92),(R (R Z5128 u36 36) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2044,(R Z5715 u124 124),Z2044,Z2044⟩,⟨(R u57 Z2937 57),Z7475,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z470,Z4560,Z470,Z470⟩,⟨(R Z1234 u96 96),Z5304,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2242,Z5834,Z2242,Z2242⟩,Z3323⟩,⟨⟨Z644,Z4810,Z644,Z644⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5410 u124 124),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2452,Z6764,Z2452,Z2452⟩,Z3609⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3873,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z909 82),Z4969,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1900,(R (R Z5658 u36 36) u100 100),Z1900,Z1900⟩,⟨(R Z2714 u124 124),Z7158,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u71 Z330 71),Z4290,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,Z5158,Z1076,Z1076⟩,⟨Z2083,(R Z5766 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7719,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z500,Z4648,Z500,Z500⟩,⟨(R u28 Z1291 28),Z5326,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5868 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3385⟩,⟨⟨Z680,(R (R Z4844 u36 36) u100 100),Z680,Z680⟩,⟨(R Z1600 u96 96),(R (R Z5447 u36 36) u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6884 u75 75),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3663⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,⟨Z948,(R Z5027 u124 124),Z948,Z948⟩,⟨Z1937,(R (R Z5675 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u119 Z2855 119),(R Z7270 u75 75),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u71 Z362 71),Z4392,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R Z5188 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z5791,Z2151,Z2151⟩,⟨(R u57 Z3033 57),Z7849,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,Z4737,Z555,Z555⟩,⟨(R Z1393 u75 75),(R (R Z5360 u36 36) u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6481,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3451⟩,⟨⟨(R u71 Z733 71),Z4869,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5487,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z802,Z4893,Z802,Z802⟩,⟨(R Z1760 u100 100),(R Z5540 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u119 Z2645 119),Z7031,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨Z288,Z4136,Z288,Z288⟩,⟨(R u28 Z990 28),Z5081,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1995 7),(R (R Z5695 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,Z7393,Z2897,Z2897⟩⟩,⟨⟨Z440,(R (R (R Z4505 u36 36) u100 100) u124 124),Z440,Z440⟩,⟨(R u32 Z1200 32),Z5272,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2217,Z5819,Z2217,Z2217⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z609,(R (R Z4787 u36 36) u100 100),Z609,Z609⟩,⟨(R Z1472 u30 30),Z5390,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2435,Z6726,Z2435,Z2435⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z4937,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1815 u100 100),(R Z5575 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2673,Z7080,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z317 7),Z4242,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R (R Z5132 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2058,(R Z5736 u124 124),Z2058,Z2058⟩,⟨(R u57 Z2941 57),Z7599,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z479,(R Z4582 u124 124),Z479,Z479⟩,⟨(R u57 Z1248 57),(R Z5312 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R Z5841 u124 124),Z2248,Z2248⟩,Z3351⟩,⟨⟨Z650,Z4816,Z650,Z650⟩,⟨(R u32 Z1554 32),(R Z5417 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2461,Z6782,Z2461,Z2461⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z914 82),(R (R Z4995 u36 36) u100 100),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1908,(R (R Z5663 u36 36) u100 100),Z1908,Z1908⟩,⟨Z2719,Z7168,Z2719,Z2719⟩⟩,⟨⟨Z334,Z4310,Z334,Z334⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5164,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u121 Z2112 121),(R Z5772 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7783,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z517,(R Z4668 u124 124),Z517,Z517⟩,⟨Z1341,Z5333,Z1341,Z1341⟩,⟨(R (R Z2294 u100 100) u124 124),Z6031,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3413⟩,⟨⟨(R u94 Z692 94),(R (R Z4848 u36 36) u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1604 u96 96),(R (R Z5451 u36 36) u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2507,Z6889,Z2507,Z2507⟩,Z3689⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4012,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z958,Z5044,Z958,Z958⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5679 u36 36) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u119 Z2859 119),Z7296,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u71 Z366 71),Z4408,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5206 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2162 u46 46),Z5796,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u28 Z560 28),Z4750,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5370,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2402,Z6587,Z2402,Z2402⟩,Z3456⟩,⟨⟨(R u71 Z746 71),Z4873,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z5500,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6928,Z2560,Z2560⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,Z4880,Z771,Z771⟩,⟨Z1717,(R (R Z5521 u36 36) u100 100),Z1717,Z1717⟩,⟨(R (R Z2586 u18 18) u54 54),Z6942,(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4060,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z5053,Z969,Z969⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5684 u36 36) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u119 Z2865 119),Z7328,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨Z386,(R (R Z4480 u36 36) u100 100),Z386,Z386⟩,⟨(R u71 Z1169 71),(R Z5233 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5804,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3079⟩,⟨⟨Z585,Z4762,Z585,Z585⟩,⟨(R u28 Z1410 28),Z5376,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2420,Z6659,Z2420,Z2420⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z810 u96 96),Z4900,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨Z2655,(R Z7051 u75 75),Z2655,Z2655⟩⟩,⟨⟨Z294,Z4176,Z294,Z294⟩,⟨Z1002,(R (R Z5090 u36 36) u100 100),Z1002,Z1002⟩,⟨(R u71 Z2016 71),(R (R (R Z5700 u36 36) u100 100) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2910 119),Z7440,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z456,Z4524,Z456,Z456⟩,⟨Z1224,(R Z5283 u124 124),Z1224,Z1224⟩,⟨Z2232,Z5824,Z2232,Z2232⟩,(R u119 Z3257 119)⟩,⟨⟨Z629,Z4793,Z629,Z629⟩,⟨Z1487,Z5396,Z1487,Z1487⟩,⟨Z2441,Z6735,Z2441,Z2441⟩,Z3570⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3859,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z899 82),Z4945,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1879,(R Z5584 u124 124),Z1879,Z1879⟩,⟨Z2684,Z7116,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z322 71),Z4260,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1064,(R (R Z5137 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2072,(R Z5752 u124 124),Z2072,Z2072⟩,⟨(R u57 Z2946 57),Z7658,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z487,(R Z4616 u124 124),Z487,Z487⟩,⟨(R u121 Z1274 121),Z5318,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,Z5854,Z2258,Z2258⟩,Z3359⟩,⟨⟨Z657,Z4825,Z657,Z657⟩,⟨Z1579,Z5425,Z1579,Z1579⟩,⟨(R (R Z2478 u46 46) u64 64),Z6836,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,⟨Z935,(R (R Z5001 u36 36) u100 100),Z935,Z935⟩,⟨Z1921,(R (R Z5668 u36 36) u100 100),Z1921,Z1921⟩,⟨(R u119 Z2758 119),(R Z7221 u75 75),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u7 Z339 7),Z4358,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u82 Z1108 82),(R Z5176 u124 124),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2123 121),Z5778,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),Z7810,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z548,Z4708,Z548,Z548⟩,⟨Z1378,(R (R Z5353 u36 36) u100 100),Z1378,Z1378⟩,⟨(R Z2319 u46 46),Z6087,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3427⟩,⟨⟨(R u7 Z714 7),Z4862,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5471 u124 124),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2522 57),Z6895,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,Z4884,Z780,Z780⟩,⟨Z1744,(R (R Z5525 u36 36) u100 100),Z1744,Z1744⟩,⟨(R (R Z2607 u118 118) u122 122),Z6971,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z977,Z5067,Z977,Z977⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5688 u36 36) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u119 Z2872 119),Z7351,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4489 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5252 u36 36) u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2189,(R Z5809 u124 124),Z2189,Z2189⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z594 u75 75),(R (R Z4772 u36 36) u100 100),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R u28 Z1414 28),Z5381,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2428,Z6695,Z2428,Z2428⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4907,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1789 u36 36),Z5561,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2659,Z7064,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),Z4188,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u82 Z1009 82),(R Z5113 u124 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R (R Z5704 u36 36) u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7458,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z461,(R Z4548 u124 124),Z461,Z461⟩,⟨Z1231,(R Z5290 u124 124),Z1231,Z1231⟩,⟨(R Z2239 u75 75),(R Z5830 u124 124),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3319⟩,⟨⟨Z637,Z4798,Z637,Z637⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5403,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2449,(R Z6749 u75 75),Z2449,Z2449⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z905 82),Z4951,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1897,(R (R Z5655 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2699,Z7143,Z2699,Z2699⟩⟩,⟨⟨(R u71 Z327 71),Z4280,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1073,Z5151,Z1073,Z1073⟩,⟨(R Z2079 u100 100),Z5758,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2956 121),Z7701,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z491,Z4638,Z491,Z491⟩,⟨(R u121 Z1280 121),Z5322,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2272,(R Z5860 u124 124),Z2272,Z2272⟩,Z3378⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4841 u36 36) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1595,(R (R Z5444 u36 36) u100 100),Z1595,Z1595⟩,⟨Z2489,Z6869,Z2489,Z2489⟩,Z3649⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3886,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z942,(R Z5019 u124 124),Z942,Z942⟩,⟨Z1925,(R (R Z5672 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u119 Z2852 119),(R Z7259 u75 75),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4376 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5182,Z1129,Z1129⟩,⟨Z2131,(R Z5784 u124 124),Z2131,Z2131⟩,⟨(R u57 Z3030 57),Z7843,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4732 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R Z5357 u36 36) u100 100),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2336,(R Z6219 u75 75),Z2336,Z2336⟩,Z3445⟩,⟨⟨(R u7 Z722 7),(R Z4866 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5483,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6899,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z795,Z4889,Z795,Z795⟩,⟨Z1757,(R (R Z5529 u36 36) u100 100),Z1757,Z1757⟩,⟨(R Z2634 u55 55),Z6990,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨Z269,Z4120,Z269,Z269⟩,⟨(R u28 Z987 28),(R (R Z5076 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),(R (R Z5692 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2876 119),Z7384,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4496 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1195,(R (R (R Z5256 u36 36) u100 100) u124 124),Z1195,Z1195⟩,⟨Z2207,(R Z5814 u124 124),Z2207,Z2207⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R Z598 u92 92),(R Z4782 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1469 u30 30),Z5387,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2432,Z6718,Z2432,Z2432⟩,Z3522⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z4919 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5570 u124 124),Z1805,Z1805⟩,⟨Z2668,Z7071,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z314 7),Z4224,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R (R Z5129 u36 36) u100 100),Z1023,Z1023⟩,⟨(R Z2052 u36 36),Z5722,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2938 57),Z7483,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z473,Z4564,Z473,Z473⟩,⟨Z1235,(R Z5305 u124 124),Z1235,Z1235⟩,⟨Z2243,(R Z5835 u124 124),Z2243,Z2243⟩,Z3326⟩,⟨⟨Z646,(R Z4811 u124 124),Z646,Z646⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5413 u124 124),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2453,Z6768,Z2453,Z2453⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z910 82),(R Z4977 u124 124),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1902,(R (R Z5659 u36 36) u100 100),Z1902,Z1902⟩,⟨(R (R Z2716 u100 100) u124 124),Z7159,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z331 71),Z4298,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,Z5159,Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5768,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z7727,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,Z4652,Z503,Z503⟩,⟨(R (R Z1313 u18 18) u30 30),(R (R Z5328 u36 36) u100 100),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨(R Z2291 u124 124),(R Z5869 u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3386⟩,⟨⟨(R u94 Z681 94),(R (R Z4845 u36 36) u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1601 u96 96),(R (R Z5448 u36 36) u100 100),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6885,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3670⟩⟩,⟨⟨⟨Z188,Z3988,Z188,Z188⟩,⟨Z950,(R Z5040 u124 124),Z950,Z950⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5676 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u119 Z2856 119),(R Z7287 u75 75),(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u71 Z363 71),Z4396,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5190 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z5793,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z556 28),(R (R Z4739 u36 36) u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R (R Z5361 u36 36) u100 100) u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6513,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3452⟩,⟨⟨(R u71 Z739 71),Z4870,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z5492 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6920,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z805 u96 96),Z4894,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1761 u100 100),Z5542,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u119 Z2646 119),Z7032,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨Z289,(R (R Z4144 u36 36) u100 100),Z289,Z289⟩,⟨(R Z993 u18 18),Z5082,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨(R u71 Z2007 71),(R (R (R Z5696 u36 36) u100 100) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z7412,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z447,(R (R (R Z4506 u36 36) u100 100) u124 124),Z447,Z447⟩,⟨Z1209,(R Z5275 u124 124),Z1209,Z1209⟩,⟨Z2220,Z5820,Z2220,Z2220⟩,(R Z3234 u64 64)⟩,⟨⟨Z620,Z4788,Z620,Z620⟩,⟨(R u94 Z1475 94),Z5391,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2437,Z6729,Z2437,Z2437⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z891 82),Z4938,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R Z1816 u100 100),Z5576,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2675,Z7096,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z318 71),(R Z4248 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1047,(R (R Z5133 u36 36) u100 100),Z1047,Z1047⟩,⟨Z2059,(R Z5741 u124 124),Z2059,Z2059⟩,⟨(R u57 Z2942 57),Z7603,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z480,(R Z4584 u124 124),Z480,Z480⟩,⟨(R u57 Z1253 57),Z5313,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2249,(R Z5845 u124 124),Z2249,Z2249⟩,Z3352⟩,⟨⟨Z651,Z4817,Z651,Z651⟩,⟨(R u32 Z1556 32),(R (R Z5419 u36 36) u100 100),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2463,Z6791,Z2463,Z2463⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z915 82),(R (R Z4996 u36 36) u100 100),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1911,(R (R Z5664 u36 36) u100 100),Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u55 55),(R Z7177 u75 75),(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z335 7),Z4311,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z5170 u124 124),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z5773,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7791,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z518,(R Z4686 u124 124),Z518,Z518⟩,⟨(R u28 Z1346 28),Z5336,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2295,Z6041,Z2295,Z2295⟩,Z3415⟩,⟨⟨(R Z700 u110 110),Z4850,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1605,(R (R (R Z5452 u36 36) u100 100) u124 124),Z1605,Z1605⟩,⟨(R u57 Z2509 57),Z6890,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4028,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z961,(R Z5045 u124 124),Z961,Z961⟩,⟨Z1951,(R (R Z5680 u36 36) u100 100),Z1951,Z1951⟩,⟨(R u119 Z2860 119),Z7298,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4416 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R (R Z5210 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z5797,Z2164,Z2164⟩,(R u121 Z3058 121)⟩,⟨⟨(R u28 Z562 28),Z4754,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5371 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2404,Z6589,Z2404,Z2404⟩,Z3458⟩,⟨⟨(R u71 Z751 71),(R Z4874 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5501 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,Z6933,Z2563,Z2563⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z772 32),(R Z4881 u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1729,(R (R Z5522 u36 36) u100 100),Z1729,Z1729⟩,⟨(R u82 Z2590 82),Z6960,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4068,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z970,(R Z5054 u124 124),Z970,Z970⟩,⟨(R Z1973 u118 118),(R (R (R Z5685 u36 36) u100 100) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 Z2866 119),Z7332,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨Z387,(R (R Z4482 u36 36) u100 100),Z387,Z387⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5247 u36 36) u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R Z2186 u122 122),(R Z5805 u124 124),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u28 Z3080 28)⟩,⟨⟨Z587,Z4763,Z587,Z587⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5377,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2423,Z6675,Z2423,Z2423⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R Z4901 u124 124),Z811,Z811⟩,⟨Z1779,Z5556,Z1779,Z1779⟩,⟨(R u119 Z2656 119),Z7053,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z295,Z4180,Z295,Z295⟩,⟨Z1003,(R Z5100 u124 124),Z1003,Z1003⟩,⟨(R u71 Z2018 71),(R (R Z5701 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2911 119),Z7441,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨Z458,Z4528,Z458,Z458⟩,⟨Z1227,Z5284,Z1227,Z1227⟩,⟨Z2236,(R Z5826 u124 124),Z2236,Z2236⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z631,Z4794,Z631,Z631⟩,⟨Z1490,Z5397,Z1490,Z1490⟩,⟨Z2443,Z6737,Z2443,Z2443⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z902 82),Z4946,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1885,(R Z5586 u124 124),Z1885,Z1885⟩,⟨(R Z2691 u36 36),Z7124,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4266 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1067,(R Z5146 u124 124),Z1067,Z1067⟩,⟨Z2076,Z5755,Z2076,Z2076⟩,⟨(R u57 Z2947 57),Z7665,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z488,Z4624,Z488,Z488⟩,⟨(R u121 Z1276 121),Z5319,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,(R Z5855 u124 124),Z2261,Z2261⟩,Z3372⟩,⟨⟨Z663,(R (R Z4838 u36 36) u100 100),Z663,Z663⟩,⟨Z1590,Z5426,Z1590,Z1590⟩,⟨(R (R Z2480 u46 46) u64 64),Z6837,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3644⟩⟩,⟨⟨⟨Z162,Z3883,Z162,Z162⟩,⟨Z938,(R Z5010 u124 124),Z938,Z938⟩,⟨Z1922,(R (R Z5669 u36 36) u100 100),Z1922,Z1922⟩,⟨(R u119 Z2761 119),(R Z7234 u75 75),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u7 Z340 7),Z4360,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z5178,(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u121 Z2125 121),Z5780,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),Z7813,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4714 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1385,(R (R Z5354 u36 36) u100 100),Z1385,Z1385⟩,⟨(R Z2320 u46 46),Z6095,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3428⟩,⟨⟨(R u7 Z716 7),Z4863,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5476,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2535 121),Z6896,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z785,Z4886,Z785,Z785⟩,⟨Z1746,(R (R Z5526 u36 36) u100 100),Z1746,Z1746⟩,⟨Z2613,Z6973,Z2613,Z2613⟩⟩,⟨⟨Z247,Z4108,Z247,Z247⟩,⟨(R u28 Z978 28),(R Z5071 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1977,(R (R Z5689 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u119 Z2873 119),Z7366,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4491 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R (R Z5253 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2194,Z5810,Z2194,Z2194⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4774,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨Z1447,Z5382,Z1447,Z1447⟩,⟨Z2429,Z6713,Z2429,Z2429⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z4909 u36 36) u100 100),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1790 u36 36),Z5562,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2663,Z7066,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z305 7),Z4200,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u82 Z1012 82),Z5114,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R (R Z5705 u36 36) u100 100) u124 124),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z2933 57),Z7459,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z467,Z4552,Z467,Z467⟩,⟨(R Z1232 u96 96),(R Z5296 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2240 u75 75),Z5831,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3321⟩,⟨⟨Z638,Z4799,Z638,Z638⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5406 u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2450,(R Z6760 u75 75),Z2450,Z2450⟩,Z3595⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3866,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z906 82),(R Z4964 u124 124),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1898,(R (R Z5656 u36 36) u100 100),Z1898,Z1898⟩,⟨Z2705,Z7148,Z2705,Z2705⟩⟩,⟨⟨(R u71 Z328 71),Z4284,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1074,(R Z5155 u124 124),Z1074,Z1074⟩,⟨(R Z2081 u100 100),(R Z5759 u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2957 121),Z7702,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z492,(R Z4644 u124 124),Z492,Z492⟩,⟨Z1282,Z5323,Z1282,Z1282⟩,⟨Z2275,(R Z5862 u124 124),Z2275,Z2275⟩,Z3382⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4842 u36 36) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1597,(R (R Z5445 u36 36) u100 100),Z1597,Z1597⟩,⟨Z2498,Z6878,Z2498,Z2498⟩,Z3651⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z3927 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z943,Z5021,Z943,Z943⟩,⟨Z1928,(R (R Z5673 u36 36) u100 100),Z1928,Z1928⟩,⟨(R u119 Z2853 119),(R Z7261 u75 75),(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u7 Z344 7),Z4380,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5184,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z5786 u124 124),Z2136,Z2136⟩,⟨(R u57 Z3031 57),Z7844,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z553,Z4733,Z553,Z553⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5358 u36 36) u100 100),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6279,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u7 Z723 7),Z4867,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5485,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R Z6913 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z797,Z4891,Z797,Z797⟩,⟨Z1758,(R (R (R Z5530 u36 36) u100 100) u124 124),Z1758,Z1758⟩,⟨(R Z2635 u55 55),Z7005,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z270,Z4124,Z270,Z270⟩,⟨(R u28 Z988 28),Z5079,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1990 7),(R (R Z5693 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2877 119),Z7388,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4500 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1196 32),Z5268,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2210,(R Z5816 u124 124),Z2210,Z2210⟩,Z3211⟩,⟨⟨Z599,Z4784,Z599,Z599⟩,⟨(R Z1470 u30 30),(R Z5388 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2433,Z6720,Z2433,Z2433⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4930,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u100 100),Z5572,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2670,Z7073,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z315 7),Z4228,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,(R (R Z5130 u36 36) u100 100),Z1032,Z1032⟩,⟨(R Z2053 u36 36),(R Z5723 u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2939 57),Z7484,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z476,Z4568,Z476,Z476⟩,⟨(R u57 Z1239 57),(R Z5308 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z5837 u124 124),Z2245,Z2245⟩,Z3335⟩,⟨⟨Z647,Z4812,Z647,Z647⟩,⟨(R (R u94 Z1547 94) u96 96),Z5414,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2454,Z6775,Z2454,Z2454⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z911 82),(R (R Z4991 u36 36) u100 100),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1903,(R (R Z5660 u36 36) u100 100),Z1903,Z1903⟩,⟨(R (R Z2717 u100 100) u124 124),Z7163,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4306 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5160,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7728,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z514,Z4656,Z514,Z514⟩,⟨(R u82 Z1322 82),Z5330,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5871 u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3388⟩,⟨⟨(R u94 Z684 94),(R (R Z4846 u36 36) u100 100),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1602 u96 96),(R (R Z5449 u36 36) u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2505 u128 128),Z6886,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3675⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4002 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z952,Z5041,Z952,Z952⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5677 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u119 Z2857 119),Z7294,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u71 Z364 71),Z4400,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5192 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),(R Z5794 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3055 121)⟩,⟨⟨Z557,Z4745,Z557,Z557⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5362 u36 36) u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2347 u125 125),Z6517,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3454⟩,⟨⟨(R u71 Z740 71),Z4871,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z5497 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6921,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z807 u96 96),(R Z4896 u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1762 u100 100),Z5544,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2649,Z7034,Z2649,Z2649⟩⟩,⟨⟨Z291,Z4148,Z291,Z291⟩,⟨(R u82 Z997 82),Z5084,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u71 Z2010 71),(R (R Z5697 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z7419,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z450,(R (R (R Z4507 u36 36) u100 100) u124 124),Z450,Z450⟩,⟨Z1215,Z5276,Z1215,Z1215⟩,⟨Z2221,(R Z5821 u124 124),Z2221,Z2221⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨Z621,Z4789,Z621,Z621⟩,⟨(R u94 Z1476 94),Z5392,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2438,(R Z6731 u75 75),Z2438,Z2438⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z892 82),(R (R Z4940 u36 36) u100 100),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1817,(R Z5579 u124 124),Z1817,Z1817⟩,⟨Z2677,Z7103,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),Z4252,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,(R (R Z5134 u36 36) u100 100),Z1049,Z1049⟩,⟨Z2064,Z5744,Z2064,Z2064⟩,⟨(R u57 Z2943 57),Z7628,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z481,Z4596,Z481,Z481⟩,⟨(R u121 Z1265 121),(R (R Z5315 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,(R Z5848 u124 124),Z2252,Z2252⟩,Z3353⟩,⟨⟨Z652,Z4818,Z652,Z652⟩,⟨(R u32 Z1557 32),Z5421,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2472,Z6807,Z2472,Z2472⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R (R Z4997 u36 36) u100 100),Z917,Z917⟩,⟨Z1914,(R (R Z5665 u36 36) u100 100),Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u55 55),(R Z7184 u75 75),(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨(R u7 Z336 7),Z4312,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u82 Z1103 82),Z5171,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2117 121),Z5774,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7792,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z519,(R Z4688 u124 124),Z519,Z519⟩,⟨(R u28 Z1347 28),(R Z5338 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z6043,Z2310,Z2310⟩,Z3422⟩,⟨⟨Z705,Z4856,Z705,Z705⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5453 u36 36) u100 100),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u57 Z2512 57),Z6892,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4038,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z964,(R Z5049 u124 124),Z964,Z964⟩,⟨Z1954,(R (R Z5681 u36 36) u100 100),Z1954,Z1954⟩,⟨(R u119 Z2862 119),Z7301,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u71 Z368 71),Z4420,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R (R Z5223 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z5800 u124 124),Z2171,Z2171⟩,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z563 28),(R (R Z4756 u36 36) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5372,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2407,Z6611,Z2407,Z2407⟩,Z3469⟩,⟨⟨(R Z754 u75 75),Z4875,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1704 65),Z5503,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u54 54),Z6934,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z774 32),Z4882,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1735 u36 36),(R (R Z5523 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u82 Z2596 82),Z6967,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4076 u36 36) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z975 28),(R Z5056 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5686 u36 36) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u119 Z2868 119),Z7334,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4484 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R (R Z5248 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5806,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u28 Z3091 28)⟩,⟨⟨Z590,(R Z4766 u124 124),Z590,Z590⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5378,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2424,Z6683,Z2424,Z2424⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4903 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u36 36),(R Z5557 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u119 Z2657 119),Z7055,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z296,(R Z4181 u124 124),Z296,Z296⟩,⟨Z1006,(R (R Z5103 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5702 u36 36) u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u119 Z2914 119),Z7442,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z459,Z4540,Z459,Z459⟩,⟨(R Z1229 u96 96),Z5285,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2237 u75 75),Z5828,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3317⟩,⟨⟨Z632,Z4795,Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z5401 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2446,Z6744,Z2446,Z2446⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z903 82),Z4948,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1893,(R (R Z5653 u36 36) u100 100),Z1893,Z1893⟩,⟨Z2693,Z7126,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4268 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1070,Z5148,Z1070,Z1070⟩,⟨(R Z2077 u100 100),Z5756,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2948 57),Z7682,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z489,Z4630,Z489,Z489⟩,⟨(R u121 Z1277 121),Z5320,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2267 u36 36),Z5856,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3375⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4839 u36 36) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1591,(R Z5429 u124 124),Z1591,Z1591⟩,⟨Z2485,Z6854,Z2485,Z2485⟩,Z3645⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3884,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z940,Z5013,Z940,Z940⟩,⟨Z1923,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1923,Z1923⟩,⟨Z2764,(R Z7244 u75 75),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),(R Z4362 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u82 Z1114 82),Z5180,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 Z2126 121),(R Z5781 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),Z7815,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z550,(R Z4716 u124 124),Z550,Z550⟩,⟨(R (R Z1388 u75 75) u92 92),(R (R Z5355 u36 36) u100 100),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2332,Z6155,Z2332,Z2332⟩,Z3430⟩,⟨⟨(R u7 Z719 7),Z4864,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z5478,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6897,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,(R Z4887 u124 124),Z788,Z788⟩,⟨Z1755,(R (R Z5527 u36 36) u100 100),Z1755,Z1755⟩,⟨Z2616,Z6976,Z2616,Z2616⟩⟩,⟨⟨Z267,Z4110,Z267,Z267⟩,⟨(R u28 Z979 28),Z5073,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1981 7),(R (R Z5690 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2874 119),Z7368,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4492 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1184 32),(R (R Z5254 u36 36) u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2196,Z5811,Z2196,Z2196⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4775,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1461,Z5384,Z1461,Z1461⟩,⟨Z2430,Z6715,Z2430,Z2430⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4914,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1791,(R Z5564 u124 124),Z1791,Z1791⟩,⟨Z2666,Z7069,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4208 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1015,(R (R Z5127 u36 36) u100 100),Z1015,Z1015⟩,⟨Z2030,(R (R (R Z5707 u36 36) u100 100) u124 124),Z2030,Z2030⟩,⟨(R u57 Z2935 57),Z7470,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z469,Z4556,Z469,Z469⟩,⟨(R Z1233 u96 96),(R Z5301 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2241 u75 75),(R Z5833 u124 124),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3322⟩,⟨⟨Z641,(R (R Z4801 u36 36) u100 100),Z641,Z641⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5407,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2451,(R Z6762 u75 75),Z2451,Z2451⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z908 82),(R (R Z4967 u36 36) u100 100),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1899,(R (R Z5657 u36 36) u100 100),Z1899,Z1899⟩,⟨(R (R Z2713 u100 100) u124 124),Z7154,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),Z4288,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1075,Z5156,Z1075,Z1075⟩,⟨(R Z2082 u100 100),Z5760,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2961 121),Z7703,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,Z4646,Z499,Z499⟩,⟨Z1288,(R Z5325 u124 124),Z1288,Z1288⟩,⟨Z2281,(R Z5864 u124 124),Z2281,Z2281⟩,Z3384⟩,⟨⟨Z679,(R (R Z4843 u36 36) u100 100),Z679,Z679⟩,⟨Z1598,(R (R Z5446 u36 36) u100 100),Z1598,Z1598⟩,⟨(R (R Z2501 u110 110) u128 128),Z6879,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3661⟩⟩,⟨⟨⟨Z181,Z3976,Z181,Z181⟩,⟨Z945,Z5026,Z945,Z945⟩,⟨Z1931,(R (R Z5674 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u119 Z2854 119),(R Z7263 u75 75),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u71 Z361 71),Z4384,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5185 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,(R Z5788 u124 124),Z2145,Z2145⟩,⟨(R u57 Z3032 57),Z7846,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4735,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5359 u36 36) u100 100),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6435,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R u7 Z725 7),Z4868,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5486 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6917,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,(R Z4892 u124 124),Z799,Z799⟩,⟨(R Z1759 u100 100),(R (R Z5531 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2642,Z7007,Z2642,Z2642⟩⟩,⟨⟨Z286,Z4128,Z286,Z286⟩,⟨Z989,Z5080,Z989,Z989⟩,⟨(R u7 Z1992 7),(R (R Z5694 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z7392,Z2878,Z2878⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4504 u36 36) u100 100),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u32 Z1197 32),Z5270,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2213,Z5818,Z2213,Z2213⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨Z602,Z4785,Z602,Z602⟩,⟨(R Z1471 u30 30),Z5389,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2434,Z6725,Z2434,Z2434⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4935 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u100 100),Z5574,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2671,Z7078,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z316 7),Z4232,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,(R (R Z5131 u36 36) u100 100),Z1044,Z1044⟩,⟨(R Z2055 u36 36),(R Z5730 u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2940 57),Z7586,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z478,Z4578,Z478,Z478⟩,⟨(R u57 Z1242 57),(R Z5310 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,Z5838,Z2246,Z2246⟩,Z3337⟩,⟨⟨Z649,(R (R Z4814 u36 36) u100 100),Z649,Z649⟩,⟨Z1553,(R Z5415 u124 124),Z1553,Z1553⟩,⟨Z2459,Z6780,Z2459,Z2459⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z913 82),(R (R Z4993 u36 36) u100 100),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1905,(R (R (R Z5661 u36 36) u100 100) u124 124),Z1905,Z1905⟩,⟨(R (R Z2718 u100 100) u124 124),Z7167,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4308 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5163 u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z5771,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7774,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z515,Z4660,Z515,Z515⟩,⟨(R u94 (R u82 Z1331 82) 94),Z5332,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6029,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3390⟩,⟨⟨Z689,(R (R (R Z4847 u36 36) u100 100) u124 124),Z689,Z689⟩,⟨(R Z1603 u96 96),(R (R Z5450 u36 36) u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6888,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3677⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4004 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z954,Z5042,Z954,Z954⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5678 u36 36) u100 100) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u119 Z2858 119),Z7295,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u71 Z365 71),Z4404,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R (R Z5196 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z5795,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u28 Z558 28),(R Z4749 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5368,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2401,Z6527,Z2401,Z2401⟩,Z3455⟩,⟨⟨(R u71 Z745 71),Z4872,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5498,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z6923,Z2556,Z2556⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z808 u96 96),Z4897,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1763,Z5545,Z1763,Z1763⟩,⟨(R u119 Z2651 119),(R Z7038 u75 75),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z292,Z4168,Z292,Z292⟩,⟨(R u82 Z999 82),(R Z5086 u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u71 Z2012 71),(R (R Z5698 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z7421,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z452,(R (R (R Z4508 u36 36) u100 100) u124 124),Z452,Z452⟩,⟨Z1220,Z5280,Z1220,Z1220⟩,⟨Z2223,Z5822,Z2223,Z2223⟩,(R u119 Z3254 119)⟩,⟨⟨Z625,Z4791,Z625,Z625⟩,⟨(R u94 Z1478 94),Z5393,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2439,Z6732,Z2439,Z2439⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z894 82),Z4942,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1871,(R Z5582 u124 124),Z1871,Z1871⟩,⟨Z2679,Z7105,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z320 71),Z4254,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1056,(R (R Z5135 u36 36) u100 100),Z1056,Z1056⟩,⟨Z2070,(R Z5745 u124 124),Z2070,Z2070⟩,⟨(R u57 Z2944 57),Z7641,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z482,Z4610,Z482,Z482⟩,⟨(R u121 Z1270 121),Z5316,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R Z5850 u124 124),Z2254,Z2254⟩,Z3355⟩,⟨⟨Z653,Z4820,Z653,Z653⟩,⟨(R u32 Z1560 32),Z5423,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6815,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,(R (R Z4999 u36 36) u100 100),Z921,Z921⟩,⟨Z1919,(R (R Z5666 u36 36) u100 100),Z1919,Z1919⟩,⟨(R Z2744 u54 54),(R Z7198 u75 75),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4322 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1104 94),Z5172,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u121 Z2119 121),Z5776,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z7806,Z3018,Z3018⟩⟩,⟨⟨Z546,Z4692,Z546,Z546⟩,⟨(R u28 Z1349 28),Z5339,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2316 u46 46),Z6057,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3424⟩,⟨⟨(R u7 Z707 7),(R Z4857 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5461,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u57 Z2518 57),Z6893,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4044 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z966,Z5050,Z966,Z966⟩,⟨Z1957,(R (R Z5682 u36 36) u100 100),Z1957,Z1957⟩,⟨(R u119 Z2863 119),Z7303,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4472 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5225,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2177,Z5801,Z2177,Z2177⟩,(R u121 Z3060 121)⟩,⟨⟨(R u28 Z566 28),Z4759,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5374,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2413,Z6623,Z2413,Z2413⟩,Z3471⟩,⟨⟨Z758,Z4876,Z758,Z758⟩,⟨Z1706,(R Z5504 u124 124),Z1706,Z1706⟩,⟨(R (R Z2582 u18 18) u54 54),Z6935,(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩,Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35015 ok35015)
