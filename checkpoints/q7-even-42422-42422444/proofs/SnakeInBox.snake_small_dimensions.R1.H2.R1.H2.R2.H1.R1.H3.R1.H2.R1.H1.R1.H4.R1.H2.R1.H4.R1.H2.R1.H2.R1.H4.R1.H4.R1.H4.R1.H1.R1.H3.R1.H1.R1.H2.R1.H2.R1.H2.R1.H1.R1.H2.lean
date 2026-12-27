import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33058 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359083) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 1080980466318344246) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 1103473178103300116) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339076) (lf 6272568601973985820684) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 109960827576452) (lf 119856096542810) (lf 109960827576452) (lf 109960827576452)) (node (lf 7046750217) (lf 1080966172667363386) (lf 7046750217) (lf 7046750217)) (node (lf 120410282221763) (lf 1130494776941264932) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436235982) (lf 7231916391796985692180) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1204243) (lf 954848891365916700) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 8855464092651374805076) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1130522266477199422) (lf 14295916691) (lf 14295916691)) (node (lf 8523735103) (lf 855771897110446112) (lf 8523735103) (lf 8523735103))) (node (node (lf 1269787) (lf 1026915281094344748) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 125352782266468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288969) (lf 6125057697579801018376) (lf 6510288969) (lf 6510288969)) (node (lf 3375413) (lf 1071961172301643838) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8456503350) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 1103512760522489876) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798886) (lf 7969714092754625363980) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017453136398098442) (lf 9060728938) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 963880279876485192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1130496976098770982) (lf 130305886871749) (lf 130305886871749)) (node (lf 811059) (lf 6789095455934860443670) (lf 811059) (lf 811059))) (node (node (lf 5704687637) (lf 1035913684256079900) (lf 5704687637) (lf 5704687637)) (node (lf 16174686353) (lf 1080981565830070358) (lf 16174686353) (lf 16174686353)) (node (lf 119311307415701) (lf 138001997692998) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 7453313358275015016484) (lf 3260675) (lf 3260675))) (node (node (lf 120409073885339) (lf 837768493851426868) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732696719070832476190) (lf 1103472077786349576) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610379350171) (lf 6494019600652427411464) (lf 122610379350171) (lf 122610379350171)) (lf 3211583))) (node (node (node (lf 4630814725) (lf 954848892238331932) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 900822186498523194) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745223) (lf 137998776467478) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032807) (lf 792710507210866700) (lf 8121032807) (lf 8121032807))) (node (node (lf 81605370723245044590002182) (lf 774704905868115996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1080973870188331080) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1130504672948715562) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763))) (node (node (lf 3691241495) (lf 94566053494828) (lf 3691241495) (lf 3691241495)) (node (lf 1387137825643986964) (lf 1026940569861783642) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653084887) (lf 6051162634893771505672) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260687) (lf 7231952430489609371686) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 1026919677798645812) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 1103500665089097736) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 7969849198544423469064) (lf 53332690034775) (lf 53332690034775)) (lf 3375437))) (node (node (node (lf 581639) (lf 981886982677020730) (lf 581639) (lf 581639)) (node (lf 6912663591) (lf 981886980462428218) (lf 6912663591) (lf 6912663591)) (node (lf 14564270217) (lf 1130534358689366042) (lf 14564270217) (lf 14564270217)) (node (lf 16175177933) (lf 7231844334202947633172) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 837755299711893532) (lf 1140957193) (lf 1140957193)) (node (lf 1062944631225090188) (lf 112158239965260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758963857) (lf 1130514568956166192) (lf 13758963857) (lf 13758963857)) (node (lf 16577781975) (lf 7305631313796454940698) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972877321) (lf 8855392013067104190508) (lf 5972877321) (lf 5972877321)) (node (lf 93696104730989123407855638) (lf 126450951569504) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 6051207670890045292552) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522845) (lf 891806191687614506) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 102261024309302) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 1130496974353940492) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 5903624713299868942348) (lf 53332690018337) (lf 53332690018337)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 1035945568885194806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1130500273425743892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 8191029985643268849676) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 125353386082400) (lf 352267) (lf 352267)) (node (lf 3825508361) (lf 1080966173606936634) (lf 3825508361) (lf 3825508361)) (node (lf 981896882577490058) (lf 1103483074781839396) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 7231979442191768993812) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 981870487788011548) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 1035944470984310868) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 1130534361105285182) (lf 14698569923) (lf 14698569923)) (node (lf 14093884494345342271550) (lf 1071944679627227168) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 50031738724379) (lf 1035922480751755308) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 131949449314410) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311374647496) (lf 7969732104954111623176) (lf 119311374647496) (lf 119311374647496)) (node (lf 3506485) (lf 972885278631592004) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 125352782102582) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 1130493676490096662) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720846534) (lf 7231862344203410636812) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 95118293049477) (lf 9060728952) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 981894678385999944) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480325) (lf 1130504672680280102) (lf 15906480325) (lf 15906480325)) (node (lf 2056437) (lf 7231844335302459260950) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283283) (lf 85770363551772) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 1026938371241181270) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 138002266128458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326211) (lf 8191327236412815376420) (lf 3326211) (lf 3326211))) (node (node (lf 120409073868947) (lf 918833288083767348) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 1130496974085505032) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 8781415865796572561416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 94567329103916) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 918836585679126586) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 1130494776270176282) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 5903633724897170210836) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 8412526031313100505116) (lf 1695889) (lf 1695889)) (node (lf 1351104630041640972) (lf 954875279644983372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1827023) (lf 1130514568553513002) (lf 1827023) (lf 1827023)) (node (lf 2007253) (lf 792716004769005590) (lf 2007253) (lf 2007253))) (node (node (lf 86871553228934) (lf 837764095804915756) (lf 86871553228934) (lf 86871553228934)) (node (lf 99517816152213) (lf 1035947769116541018) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 7969624018563054534664) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277079) (lf 8191183122324250886182) (lf 3277079) (lf 3277079))) (node (node (lf 121506840682651) (lf 8486529193584326639668) (lf 121506840682651) (lf 121506840682651)) (node (lf 13356277955) (lf 134699302060040) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 882780300735184904) (lf 69825364451415) (lf 69825364451415)) (lf 3490125))) (node (node (node (lf 1630343) (lf 102263910498362) (lf 1630343) (lf 1630343)) (node (lf 126455045701766) (lf 1035930175722487866) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829174317131) (lf 1103478676466827296) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906480301) (lf 8781370836397368541204) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 900805694495195164) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 8412679184486756958292) (lf 3288719399) (lf 3288719399)) (node (lf 113263389507728) (lf 1130525564072607792) (lf 113263389507728) (lf 113263389507728)) (node (lf 8121032761) (lf 972862188887408666) (lf 8121032761) (lf 8121032761))) (node (node (lf 5972959253) (lf 963864884700430380) (lf 5972959253) (lf 5972959253)) (node (lf 3825655861) (lf 8456585312) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769431) (lf 7969669054559328321544) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 891809490222497840) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 102263037575222) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 1130507969470382092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 6493920523659648335884) (lf 7181475939) (lf 7181475939)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 6509830161) (lf 1035947767908483126) (lf 6509830161) (lf 6509830161)) (node (lf 8412670172896167501956) (lf 1130507970007253012) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099004218327990436) (lf 7231817308207136849932) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1400971) (lf 9329115232) (lf 1400971) (lf 1400971)) (node (lf 7046897713) (lf 918844283602698312) (lf 7046897713) (lf 7046897713)) (node (lf 182524098199620) (lf 1130511269615927332) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175194349) (lf 7969885233938512265236) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 1080949679992864796) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1080980467258097748) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 1130525565414785092) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991345) (lf 8191102056431446442020) (lf 991345) (lf 991345))) (node (node (lf 85232590831888008332066826) (lf 1080958477025542188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126002723126591642) (lf 1103458883646619656) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564376776) (lf 6494001586253917896712) (lf 14564376776) (lf 14564376776)) (node (lf 3424567) (lf 972886378143219782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 126452293746742) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1130504671606538262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 738667311682322444) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7526974222789667537028) (lf 774704901438930972) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 8486529204579442917448) (lf 102816082649251) (lf 102816082649251)) (node (lf 121509793800333) (lf 1130514568285077542) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 6272631657866327261206) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283269) (lf 7822230229749414133804) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 117656200757334) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 134705073422430) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 765703203097755686) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 8412670159695316156468) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819243169) (lf 1130504670667014152) (lf 12819243169) (lf 12819243169)) (node (lf 14832853205) (lf 8191147077034557440008) (lf 14832853205) (lf 14832853205)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 98965375615028) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 954865383637680186) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490512069) (lf 1130504671874973722) (lf 13490512069) (lf 13490512069)) (node (lf 7584161865) (lf 675621314945531924) (lf 7584161865) (lf 7584161865))) (node (node (lf 1302663) (lf 981870486713974812) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 1026932871938179148) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1130534359763107882) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 828744801788035094) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780949) (lf 900814489917128748) (lf 2214780949) (lf 2214780949)) (node (lf 1098977826827436180) (lf 119855224012890) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 5903624711100845686792) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522841) (lf 891803992664358950) (lf 3522841) (lf 3522841))) (node (node (lf 121506840682637) (lf 1035926877456089140) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 1130484879725854732) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099727) (lf 909801898499457032) (lf 122610245099727) (lf 122610245099727)) (lf 3424597))) (node (node (node (lf 139273) (lf 1026937272333533268) (lf 139273) (lf 139273)) (node (lf 3825524773) (lf 102263037886522) (lf 3825524773) (lf 3825524773)) (node (lf 58829979639883) (lf 1130511269347491872) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574823) (lf 7231862348601457147924) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456909) (lf 918820092333621276) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 981901275053113428) (lf 4228243499) (lf 4228243499)) (node (lf 131955087179920) (lf 1130507972423172152) (lf 131955087179920) (lf 131955087179920)) (node (lf 2056379) (lf 6494001599448057430048) (lf 2056379) (lf 2056379))) (node (node (lf 3825475593) (lf 981879283881033772) (lf 3825475593) (lf 3825475593)) (node (lf 8120639543) (lf 1035953265735155812) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 7969687068957837836296) (lf 8120901719) (lf 8120901719)) (node (lf 3195179) (lf 891813888269008952) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 109958276907062) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1130525561656688652) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 7305577262904345001996) (lf 15369789603) (lf 15369789603)) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 88521290514576) (lf 125351037239350) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217785703672605851654) (lf 1130514567077117972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 693631315408535564) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 126452897923174) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940896786177097736) (lf 954873080621727816) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 13758980293) (lf 1130525563267301412) (lf 13758980293) (lf 13758980293)) (node (lf 974947) (lf 8191327227616722354196) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 8855464061865049227292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 981902374564741206) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 1130514570432561222) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 8781415881189735350308) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 98963160481844) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705591) (lf 1130485978969063432) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275530) (lf 7969741112153366380552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440955) (lf 999910174930747466) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 810733703893778460) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 131949449314358) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1103500666028621846) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 7453250294686092181516) (lf 7047274597) (lf 7047274597))) (node (node (lf 253969) (lf 7895981168451274506268) (lf 253969) (lf 253969)) (node (lf 837764100167843978) (lf 1035937873511891016) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 137999850209318) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 738672809240461334) (lf 2056419) (lf 2056419))) (node (node (lf 954862087049461892) (lf 900814488306368556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638464533) (lf 1026940568519573594) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 138004682096744) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293453) (lf 7969786164642314584102) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236557) (lf 963869284357554228) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752126112) (lf 1130511267736879112) (lf 12752126112) (lf 12752126112)) (node (lf 14832803997) (lf 7969822176946659196936) (lf 14832803997) (lf 14832803997)) (lf 3490121))) (node (node (node (lf 1105927) (lf 9060565046) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 963872582892437562) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125705) (lf 1130514567479771162) (lf 119310502125705) (lf 119310502125705)) (node (lf 1630363545429098538) (lf 7969687075554907602964) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695903) (lf 85770363125788) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 1026932873280389196) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214409) (lf 1103489672657010736) (lf 13893214409) (lf 13893214409)) (node (lf 8523800663) (lf 8191327228716233981974) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214780937) (lf 918828888426643500) (lf 2214780937) (lf 2214780937)) (node (lf 31339772698647) (lf 125351439925344) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 6789068426640514777096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 7969786166841337839658) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489084556) (lf 1080962874669400116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 1130491476795719692) (lf 15235375299) (lf 15235375299)) (node (lf 122610177917086) (lf 999873891047030792) (lf 122610177917086) (lf 122610177917086)) (lf 3359063))) (node (node (node (lf 900799099506311300) (lf 1035947770123173978) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288653833) (lf 1035930175990972474) (lf 3288653833) (lf 3288653833)) (node (lf 99740291233317385855918090) (lf 1130525562998865952) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 110621361578709332299202606) (lf 7969741118750436147220) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187977) (lf 954848889352650780) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 1080980466318442580) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1130534360702631992) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 7231952427191074488352) (lf 2007261) (lf 2007261))) (node (node (lf 10330573028833030750228) (lf 1035922479141093420) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 991289) (lf 125352379498596) (lf 991289) (lf 991289)) (node (lf 66526426865737) (lf 6789122469836043321352) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391789) (lf 972878681561825336) (lf 3391789) (lf 3391789))) (node (node (lf 12819112095) (lf 112158239719478) (lf 12819112095) (lf 12819112095)) (node (lf 125908377215173) (lf 1130485979774369812) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 666609717644263436) (lf 1876069) (lf 1876069)) (lf 3506533))))) (node (node (node (node (node (lf 548871) (lf 3391851) (lf 548871) (lf 548871)) (node (lf 12819095703) (lf 116556286296118) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 1130494775867523092) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339044) (lf 6493929530858903093260) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1138699) (lf 119855223881735) (lf 1138699) (lf 1138699)) (node (lf 3825606693) (lf 102262635315258) (lf 3825606693) (lf 3825606693)) (node (lf 8043708269824413548682) (lf 1130496975964553252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957436235950) (lf 7969786154746709934100) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1812111379) (lf 963856090218020892) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 1026937271326900308) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 1130525565012131902) (lf 14698602707) (lf 14698602707)) (node (lf 8523604031) (lf 7969885240535582031904) (lf 8523604031) (lf 8523604031))) (node (node (lf 32437673631771) (lf 1026915281496997932) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629402) (lf 126451891126374) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120967257) (lf 6272631650169745866760) (lf 8120967257) (lf 8120967257)) (node (lf 3391797) (lf 7969885260326791331908) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 6644097059) (lf 125351439925302) (lf 6644097059) (lf 6644097059)) (node (lf 118211393167559) (lf 1130534358286712852) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143526599) (lf 6125057699778824273932) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293082253) (lf 8456585227) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 981894676372734024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1103478676869480486) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 693636812966674454) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 1035913684658733084) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 117655798022230) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330671253) (lf 1130534361642156102) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 828752498369429540) (lf 3285391) (lf 3285391))) (node (node (lf 102815008776339) (lf 900818889574252596) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732696719070564040734) (lf 1130493675550572552) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 121510733373595) (lf 6789167505832317108232) (lf 121510733373595) (lf 121510733373595)) (lf 3244351))) (node (node (node (lf 9463472261) (lf 85771236081692) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499043) (lf 900822187169611834) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964745) (lf 1130534358420930582) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274569) (lf 7231952416195958210572) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187979) (lf 774704906270769180) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 109959619477576) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1130507971483648042) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 747680008495218710) (lf 1728691) (lf 1728691))) (node (node (lf 5838921751) (lf 94566456148012) (lf 5838921751) (lf 5838921751)) (node (lf 1387139475112755220) (lf 1026940570264436826) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610110881943) (lf 6124949611188743929864) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 7305739406784581795878) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 98963160825908) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 1130522262853320712) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 855758702970912776) (lf 69825498701915) (lf 69825498701915)) (lf 3391821))) (node (node (node (lf 1122439) (lf 1035930177937129530) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 981886981401952314) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 1130493677161185312) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177901) (lf 7305631310497920057364) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 837755300651417628) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693858444) (lf 112158642618444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174915729) (lf 1103500667773452336) (lf 16174915729) (lf 16174915729)) (node (lf 16577773782) (lf 7969714100451206758426) (lf 16577773782) (lf 16577773782))) (node (node (lf 5973155863) (lf 954857687056285740) (lf 5973155863) (lf 5973155863)) (node (lf 93696104703966975552176150) (lf 126451891093600) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603593) (lf 6124994647185017716744) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178785) (lf 972870984980430890) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 1035930175722176566) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 1103478675124649996) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338081) (lf 6051198665889813790732) (lf 6510338081) (lf 6510338081)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3539307) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 117654858416182) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1103483073708097556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 675616916899020812) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 614411) (lf 126450683084811) (lf 614411) (lf 614411)) (node (lf 7046897701) (lf 102263038083130) (lf 7046897701) (lf 7046897701)) (node (lf 981897982089117834) (lf 1130504672546062372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 7969876226739257507860) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 981870489130188828) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1080980466318524500) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1130512371275055172) (lf 14698569875) (lf 14698569875)) (node (lf 1040505) (lf 6494001601647080685604) (lf 1040505) (lf 1040505))) (node (node (lf 50031738740763) (lf 1080958476085968940) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078634) (lf 131949851967594) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 119311374647496) (lf 738665112659066888) (lf 119311374647496) (lf 119311374647496)) (node (lf 3522869) (lf 999906876395864132) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 126450951569462) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 1130494776001740822) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846502) (lf 7305649320498383061004) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552835717) (lf 8456699915) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218878664867) (lf 1035937872303882312) (lf 96218878664867) (lf 96218878664867)) (node (lf 13758931085) (lf 1130507971215212582) (lf 13758931085) (lf 13758931085)) (node (lf 2007267) (lf 7969714098252183502870) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 1080949680529866780) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 1035945570093285462) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1130534361910591562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 972867686445547556) (lf 3350935) (lf 3350935))) (node (node (lf 6862900449933387776138) (lf 918833288486420532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 1103478674856214536) (lf 105015844126878) (lf 105015844126878)) (node (lf 9224371956933029609626) (lf 6789194527430081380360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 954862086109429812) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 918836586618650682) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 1130496975293464602) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032805) (lf 6493929535256949604372) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 810733702887145500) (lf 1302667) (lf 1302667)) (node (lf 1351106279510409228) (lf 963882476886474828) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1958095) (lf 1130522265135022122) (lf 1958095) (lf 1958095)) (node (lf 2007221) (lf 7231952421693516349462) (lf 2007221) (lf 2007221))) (node (node (lf 963857191810515078) (lf 837764096744439852) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973625493) (lf 1035947769519194202) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 630578721601978376) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 828753597881057318) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 8855464075059188760628) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 137997836943368) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 7969885227341442498568) (lf 69825364451407) (lf 69825364451407)) (lf 3539277))) (node (node (node (lf 1122313) (lf 102263642112058) (lf 1122313) (lf 1122313)) (node (lf 126455515504774) (lf 102261695709242) (lf 126455515504774) (lf 126455515504774)) (node (lf 50032947060803) (lf 1130500274231050272) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 8855337961075482624028) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 8855401042256591503444) (lf 4228259887) (lf 4228259887)) (node (lf 1080977173958426768) (lf 134701986414640) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 66527500640313) (lf 6125057710773940551712) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825377289) (lf 963864886311043116) (lf 3825377289) (lf 3825377289)) (node (lf 66524279136309) (lf 131949449314400) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288983) (lf 675614717875765256) (lf 6510288983) (lf 6510288983)) (node (lf 3309863) (lf 972874283515314224) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 918844280247222326) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 1130511268005314572) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 6789068428839538032652) (lf 7181492323) (lf 7181492323)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 10625756950164884652048) (lf 119853881704502) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 1103489670777962516) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 7305604284502109274124) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1663115) (lf 9060728928) (lf 1663115) (lf 1663115)) (node (lf 7046832137) (lf 954873078608461896) (lf 7046832137) (lf 7046832137)) (node (lf 182524098199564) (lf 1130512369127571492) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175194289) (lf 891794097059708948) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161207443) (lf 85769960816668) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 116556689244244) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522515988) (lf 134703328591940) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 991329) (lf 747687705076613156) (lf 991329) (lf 991329))) (node (node (lf 85232590957989897477251082) (lf 94566456688684) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9224227823600260169882) (lf 1130480481410842632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564360392) (lf 6789149491433807593480) (lf 14564360392) (lf 14564360392)) (node (lf 3522871) (lf 999907975907491910) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 131948912394294) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1130507970141470742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 6494001588452941152268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 6862963500321660567580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 8855464086054305038408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1130522264866586662) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 6493992586751244533782) (lf 2023651) (lf 2023651))) (node (node (lf 810733704834072708) (lf 810742497369554988) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550824099) (lf 1080981566367072342) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 138003608305758) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 8781415882289246978086) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 954862085102796852) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416589985) (lf 1103486371437723656) (lf 12416589985) (lf 12416589985)) (node (lf 14832853197) (lf 792708308187611144) (lf 14832853197) (lf 14832853197)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 98965107228724) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049378) (lf 954865384040333370) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 110514274869385) (lf 1130507970409906202) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032777) (lf 6125012668180596998164) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433735) (lf 1035913683047727132) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 112157300359244) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1130504673351368752) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 8781478923887937257494) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675913) (lf 8486403088396713525292) (lf 1543675913) (lf 1543675913)) (node (lf 1098979476296204436) (lf 1080983765792981082) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002144061571270) (lf 6051198663690790535176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 909818391173873702) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 8855473082258443518004) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 1103464381473275916) (lf 14161600707) (lf 14161600707)) (node (lf 122610177982670) (lf 8191327221019652587528) (lf 122610177982670) (lf 122610177982670)) (lf 3473749))) (node (node (node (lf 4899086345) (lf 1026937272601968724) (lf 4899086345) (lf 4899086345)) (node (lf 2617548809) (lf 8486529196882861523002) (lf 2617548809) (lf 2617548809)) (node (lf 58829979607107) (lf 1130512368859136032) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 6494001592850987663380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187981) (lf 918820093004709916) (lf 1187981) (lf 1187981)) (node (lf 7449468971) (lf 981901275455766612) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1130514569493037112) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 6789149504627947126816) (lf 2056429) (lf 2056429))) (node (node (lf 5972959241) (lf 981879284820557868) (lf 5972959241) (lf 5972959241)) (node (lf 466997) (lf 8855473108646722584676) (lf 466997) (lf 466997)) (node (lf 53332287332425) (lf 6051252706886319079432) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 8781541992974418231352) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 109959216431158) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 134699570495500) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 7453151215494289850380) (lf 15504007363) (lf 15504007363)) (lf 3391845)))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 126450683084854) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1103500665894404116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 6125039685380314759180) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 126452293746699) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 8043744296414825070664) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 134701181108260) (lf 14832738507) (lf 14832738507)) (node (lf 974931) (lf 972858890352525332) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1026906485001322524) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 981902374967394390) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 1103500669249847366) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 6789194542823244169252) (lf 3219847) (lf 3219847))) (node (node (lf 120407194837147) (lf 98964100005940) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705583) (lf 1130488177992351752) (lf 69823216705583) (lf 69823216705583)) (node (lf 1558297154224275482) (lf 8191102041038283653128) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473723) (lf 999917871512141912) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 810733704162213916) (lf 1409392645) (lf 1409392645)) (node (lf 3557138469) (lf 131949851967542) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964805) (lf 1130522263792844822) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 7969759128750899150860) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385041) (lf 8043555121041219354652) (lf 385041) (lf 385041)) (node (lf 837765199679471754) (lf 109959216709704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 1130534359494672422) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 6272640665065582018582) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957683957892) (lf 981879282806997036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1387139475112869924) (lf 1080983764853325914) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110882003) (lf 5460866824533992112136) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162383) (lf 8191147093527231856678) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 981883681927544884) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465954111648) (lf 1103490769484300296) (lf 104465954111648) (lf 104465954111648)) (node (lf 14832738461) (lf 8191183105831576469512) (lf 14832738461) (lf 14832738461)) (lf 3195211))) (node (node (node (lf 73735) (lf 7113981963) (lf 73735) (lf 73735)) (node (lf 1026919682631049348) (lf 963872583295090746) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270277) (lf 1130522264061280282) (lf 14564270277) (lf 14564270277)) (node (lf 1630361895557480490) (lf 8781343814799604269076) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 7379535384781250838556) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 1026932873683042380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174932173) (lf 1130511270421233712) (lf 16174932173) (lf 16174932173)) (node (lf 8523800631) (lf 972859989864153110) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475607) (lf 918828890037256236) (lf 3825475607) (lf 3825475607)) (node (lf 34638307581975) (lf 1080989262411497568) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 7969660047360073564168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3440925) (lf 828755796904312874) (lf 3440925) (lf 3440925))) (node (node (lf 990878240020267148) (lf 1080962875072053300) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 1130493675819008012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122609909481630) (lf 1071931485487693832) (lf 122609909481630) (lf 122609909481630)) (lf 3408215))) (node (node (node (lf 900799099506311300) (lf 1035947770391609434) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046832167) (lf 8855473085556978401338) (lf 7046832167) (lf 7046832167)) (node (lf 99740291233317385788735498) (lf 134700912672800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110621361574202983892762670) (lf 747678908983590932) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 11879587985) (lf 8412670146501176623132) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 116556286394452) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 1130511271360757822) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 7969822190140798730272) (lf 1941725) (lf 1941725))) (node (node (lf 10330573028832359645192) (lf 94565114314796) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1515700) (lf 125352782151780) (lf 1515700) (lf 1515700)) (node (lf 5973385289) (lf 7453205256490795139080) (lf 5973385289) (lf 5973385289)) (node (lf 3457325) (lf 1071957873766760504) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 112158642372662) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 1130488178797658132) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139264581) (lf 8781316788803793485836) (lf 57731139264581) (lf 57731139264581)) (lf 3539301))))) (node (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 116556688949302) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1130496974890811412) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 6789077436038792790028) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 106507) (lf 119855828156506) (lf 106507) (lf 106507)) (node (lf 3288637449) (lf 102263037968442) (lf 3288637449) (lf 3288637449)) (node (lf 927853687049044106) (lf 1103478676735262756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080995317645164718) (lf 792714905257377812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 963856090620674076) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 1026937271729553492) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 134702925938750) (lf 14430134467) (lf 14430134467)) (node (lf 69826975096895) (lf 891800694129475616) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 32437539397651) (lf 1035922479409578028) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414162721943142426) (lf 1080990362460094566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120901705) (lf 6493992579054663139336) (lf 8120901705) (lf 8120901705)) (node (lf 3424565) (lf 891820485338775620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 1080989262411497526) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1130488178931875862) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 6272631652368769122316) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112710479126669) (lf 9329164394) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 981894677043822664) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849485) (lf 1130500274633703462) (lf 121509793849485) (lf 121509793849485)) (node (lf 1666396739890462770) (lf 6051252714582900473878) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626131) (lf 1080949679992946716) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 117656200675414) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1130522267282505802) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293443) (lf 8191264186018032074788) (lf 3293443) (lf 3293443))) (node (node (lf 120407194820755) (lf 918833286473154612) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251522628260181950494) (lf 1103473177297993736) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245001371) (lf 7969759126551875895304) (lf 122610245001371) (lf 122610245001371)) (lf 3277119))) (node (node (node (lf 10000343173) (lf 837764092583575559) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 900822188511789114) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 1130491477735243802) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 8191264172823892541452) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302673) (lf 7527082315773431414812) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 954875277631717452) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 1130511270018580522) (lf 1695947) (lf 1695947)) (node (lf 9224480056518695862450) (lf 6494019608349008805910) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546408279781031942) (lf 8043618180232095678508) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740197) (lf 1035947768177016922) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 6272523563778688778248) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 7453313359374526644262) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 98964100350004) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1103503963624030216) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701911) (lf 7305793433487435923464) (lf 69825498701911) (lf 69825498701911)) (lf 3440973))) (node (node (node (lf 1237127) (lf 102263641948218) (lf 1237127) (lf 1237127)) (node (lf 95668720124038) (lf 981886981804605498) (lf 95668720124038) (lf 95668720124038)) (node (lf 1663051) (lf 1130494776672829472) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 7969714097152671875092) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 8043681221830785957916) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 112158642733132) (lf 1433647) (lf 1433647)) (node (lf 16174882961) (lf 1130522265537675312) (lf 16174882961) (lf 16174882961)) (node (lf 8121147481) (lf 6789149501329412243482) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214764553) (lf 954857687458938924) (lf 2214764553) (lf 2214764553)) (node (lf 1515577) (lf 126452293746784) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 6493929528659879837704) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211559) (lf 999892582744703018) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 102261695397942) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 1130500272888872972) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 6124985642184786214924) (lf 1859683) (lf 1859683)) (lf 3440987)))) (node (node (node (node (lf 548899) (lf 3211631) (lf 548899) (lf 548899)) (node (lf 6509830173) (lf 117655797940278) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 1130504671472320532) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260036) (lf 6125012663782550487052) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1155211) (lf 9060679776) (lf 1155211) (lf 1155211)) (node (lf 7046733833) (lf 8486421118188385828936) (lf 7046733833) (lf 7046733833)) (node (lf 1679437) (lf 1130507971080994852) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 8191237155624174780436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 1026906483659112476) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 116556689129556) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 1130514570298343492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040497) (lf 6789149506826970382372) (lf 1040497) (lf 1040497))) (node (node (lf 50031738707987) (lf 94566456573996) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 8456700010) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564376788) (lf 8781388844198808289288) (lf 14564376788) (lf 14564376788)) (node (lf 3359031) (lf 1071964470836527172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 1080990361923141686) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1130496975025029142) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071983720075411622) (lf 7969732107153134878732) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552966797) (lf 9329164408) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 109959216627784) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832738445) (lf 1130511269750145062) (lf 14832738445) (lf 14832738445)) (node (lf 2007251) (lf 720658410730946582) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 1080949680932519964) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550840499) (lf 1035945570495938646) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 1130525566756962392) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3449251) (lf 1071946878650482724) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 7896161325630509187124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819308721) (lf 1130500272620437512) (lf 12819308721) (lf 12819308721)) (node (lf 9224362949183415074970) (lf 7305703361494888349704) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 954862086377865268) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 8043735281518988918842) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 1103478676064174106) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258185) (lf 6789077440436839301140) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433739) (lf 810733703289798684) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 963882478497087564) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1130525563669954602) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 7969822184643240591382) (lf 2023543) (lf 2023543))) (node (node (lf 117657878806662) (lf 837764097147093036) (lf 117657878806662) (lf 117657878806662)) (node (lf 1098979476296319140) (lf 1080983764853407834) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 118211661586583) (lf 5534689829625983565832) (lf 118211661586583) (lf 118211661586583)) (node (lf 3424537) (lf 8781478932684030279718) (lf 3424537) (lf 3424537))) (node (node (lf 88521223348365) (lf 1026919679140855860) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 1130534357481406472) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424664121374) (lf 891787499989942280) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375445))) (node (node (node (lf 73733) (lf 102263910547514) (lf 73733) (lf 73733)) (node (lf 1035923583015338118) (lf 1080966172667281466) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829040083011) (lf 1130504672277626912) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929895) (lf 6493992585651732906004) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 900805695434719260) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 963886876543598676) (lf 7449485359) (lf 7449485359)) (node (lf 131955221430416) (lf 138000521297968) (lf 131955221430416) (lf 131955221430416)) (node (lf 13872496543862660726840) (lf 7969732118148251156512) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972860937) (lf 963864886713696300) (lf 5972860937) (lf 5972860937)) (node (lf 466999) (lf 131949851967584) (lf 466999) (lf 466999)) (node (lf 66526426882121) (lf 5903651732698609958920) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408169) (lf 7969849224932702535736) (lf 3408169) (lf 3408169))) (node (node (lf 6375596059) (lf 954873077803057206) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 1130512367516958732) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 7010429357724455305228) (lf 15504023779) (lf 15504023779)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 10805829789) (lf 119854821228598) (lf 10805829789) (lf 10805829789)) (node (lf 56630687899719) (lf 1103490770289606676) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 7969687071156861091852) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1155085) (lf 8456503307) (lf 1155085) (lf 1155085)) (node (lf 7046897673) (lf 8412670170690432434248) (lf 7046897673) (lf 7046897673)) (node (lf 1495237412451287052) (lf 1130514568150859812) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177905) (lf 7969903248337021779988) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013756563) (lf 85770363469852) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 981902372954128470) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 138001863475268) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 925793) (lf 8781397866791225835556) (lf 925793) (lf 925793))) (node (node (lf 85232590957989897410068490) (lf 98962489393204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1103463281693196296) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 7305658325498614562824) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 1071965570348154950) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 8053932086) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 1130512368188047382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 6789149493632830849036) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7527046286980976582794) (lf 7527046286976412385308) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 783720904639398026) (lf 1026930674257133640) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 1130525563401519142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 7969732112650693017622) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 810742498980167724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 1080981566769725526) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1130534363252768862) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 6789194543922755797030) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 954862085505450036) (lf 1286173) (lf 1286173)) (node (lf 12752191664) (lf 1130507969201946632) (lf 12752191664) (lf 12752191664)) (node (lf 14832853149) (lf 7305739390291907379208) (lf 14832853149) (lf 14832853149)) (lf 3260743))) (node (node (node (lf 13221798021) (lf 102258474139655) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 8043744288718243676218) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 1130511268944838682) (lf 14564270279) (lf 14564270279)) (node (lf 61030076604459) (lf 7231817312605183361044) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 85769020948508) (lf 1695879) (lf 1695879)) (node (lf 130304007577765) (lf 112158239883340) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1103486374122078256) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7969849206241004863510) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825393685) (lf 900814491527741484) (lf 3825393685) (lf 3825393685)) (node (lf 34638441930791) (lf 119855224127578) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 6124985639985762959368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244315) (lf 972868785957175334) (lf 3244315) (lf 3244315))) (node (node (lf 720662262378037388) (lf 1035926878395613236) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 1130485979237498892) (lf 15235342531) (lf 15235342531)) (node (lf 1004422578034032798) (lf 972852293282758664) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490133))) (node (node (node (lf 598025) (lf 116557293224020) (lf 598025) (lf 598025)) (node (lf 7046750245) (lf 1026922977675739194) (lf 7046750245) (lf 7046750245)) (node (lf 99739700883462732043010058) (lf 1130514567882424352) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324303) (lf 6789149498030877360148) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715081) (lf 918820093944234012) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 1026937269984690260) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1103500668310323256) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 747685506053357600) (lf 2056413) (lf 2056413))) (node (node (lf 5973155873) (lf 981879285223211052) (lf 5973155873) (lf 5973155873)) (node (lf 8120639541) (lf 1035953266674679908) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769429) (lf 6125039683181291503624) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 909828286778523704) (lf 3260715) (lf 3260715))) (node (node (lf 10805829787) (lf 112156629106742) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 137998105378828) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 7969660049559096819724) (lf 15504007331) (lf 15504007331)) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 7114326070) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1103503964429336596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 7231844329804901122060) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 9329115242) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 963880277863219272) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906480331) (lf 137999715991588) (lf 15906480331) (lf 15906480331)) (node (lf 974899) (lf 1071938082557460500) (lf 974899) (lf 974899))) (node (node (lf 3557007381) (lf 1026906485403975708) (lf 3557007381) (lf 3557007381)) (node (lf 16174686381) (lf 1026938369496318038) (lf 16174686381) (lf 16174686381)) (node (lf 121510599237829) (lf 1130525565549002822) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227907) (lf 7969786163542802956324) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 98964502659124) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705567) (lf 1103469878763061256) (lf 69823216705567) (lf 69823216705567)) (node (lf 1558297154224209946) (lf 747672311913824264) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506491) (lf 1071975465952804952) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 85770967105564) (lf 2483134469) (lf 2483134469)) (node (lf 6778363941) (lf 8456699958) (lf 6778363941) (lf 6778363941)) (node (lf 57729259987013) (lf 1130525562327777302) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161895) (lf 8191120057635816423436) (lf 7584161895) (lf 7584161895))) (node (node (lf 647185) (lf 774704904257503260) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 109959619362888) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1103478677137915946) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 6494001593950499291158) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519248516) (lf 94564442882092) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1387139475112869908) (lf 119854821277786) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311441748167) (lf 5682227753418909384712) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 792724800862027814) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 981883682867068980) (lf 18143888187405) (lf 18143888187405)) (node (lf 12349472928) (lf 1130512367248523272) (lf 12349472928) (lf 12349472928)) (node (lf 995415378645057692) (lf 828737105206640648) (lf 995415378645057692) (lf 995415378645057692)) (lf 3260747))) (node (node (node (lf 188423) (lf 9329000502) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 981886979791339578) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 1130525562596212762) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164155175485482) (lf 6125039689778361270292) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7600842271574581133446) (lf 7527109337371195686940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693907620) (lf 1035940072535146572) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174932169) (lf 1103490772168654896) (lf 16174932169) (lf 16174932169)) (node (lf 7986798647) (lf 6125039693076896153626) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959255) (lf 918828890439909420) (lf 5972959255) (lf 5972959255)) (node (lf 65425170161687) (lf 125352379449440) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798001593970114710) (lf 666607518621007880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473693) (lf 855777394668585002) (lf 3473693) (lf 3473693))) (node (node (lf 990879889489035404) (lf 98964503199796) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 1103473177566429196) (lf 1613893) (lf 1613893)) (node (lf 1004422578034032798) (lf 5534689831825006821388) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424599))) (node (node (node (lf 109960357789828) (lf 119853881704455) (lf 109960357789828) (lf 109960357789828)) (node (lf 3825524745) (lf 1035930176930496570) (lf 3825524745) (lf 3825524745)) (node (lf 113813212455107) (lf 137999447556128) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058063) (lf 6789167512429386874900) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1319057) (lf 8855392004271011168284) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 116556689047636) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1130512370872401982) (lf 14698586323) (lf 14698586323)) (node (lf 137455329968348) (lf 828750299346173984) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10330573028833030750216) (lf 94566053838892) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1531963) (lf 1080989262948466788) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 7969714090555602108424) (lf 8120901717) (lf 8120901717)) (node (lf 3522861) (lf 909831585313407038) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 116554675683382) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 1130491477332590612) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139264549) (lf 6051207673089068548108) (lf 57731139264549) (lf 57731139264549)) (lf 3359079))))) (node (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 14966841503) (lf 117654187327542) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 1103478675661520916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603338648727093284) (lf 7969669056758351577100) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 221195) (lf 119856096591962) (lf 221195) (lf 221195)) (node (lf 7046832165) (lf 1080966173204283450) (lf 7046832165) (lf 7046832165)) (node (lf 981897982156300426) (lf 1130500274499485732) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131957436039342) (lf 7969822183543728963604) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10134659219) (lf 8486484144393913319452) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 1035944470581657684) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 138001460822078) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 972865487422292000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50029725442067) (lf 8855473077860397006892) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276715) (lf 126452293894246) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441764553) (lf 6789140484234552836104) (lf 119311441764553) (lf 119311441764553)) (node (lf 3473717) (lf 909834883848290372) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 125352379449398) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 1130491477466808342) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 6789140486433576091660) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 8456699911) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532266470469812234) (lf 981894677983346760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832738501) (lf 1103483074916057126) (lf 14832738501) (lf 14832738501)) (node (lf 2023669) (lf 6789122477532624715798) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670547) (lf 85769960898588) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 1026938370838528086) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 1130525565817438282) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 909817291662245924) (lf 3318163) (lf 3318163))) (node (node (lf 120409073901723) (lf 8412634130898297126964) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 1130494775062216712) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 765686710423339016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309887))) (node (node (node (lf 11074084997) (lf 981879286095626284) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 8043699252721969889338) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745221) (lf 1130493676758532122) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161893) (lf 972854492306014220) (lf 7584161893) (lf 7584161893))) (node (node (lf 1433745) (lf 810733701276532764) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 954875279242330188) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695943) (lf 1130512369530224682) (lf 1695943) (lf 1695943)) (node (lf 2007269) (lf 7969786155846221561878) (lf 2007269) (lf 2007269))) (node (node (lf 118208171532435) (lf 837764095133827116) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740181) (lf 8855473103149164445786) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 6493884492663606050824) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 7969822193439333613606) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 98964503003188) (lf 88521223397517) (lf 88521223397517)) (node (lf 6644359235) (lf 1130525561388253192) (lf 6644359235) (lf 6644359235)) (node (lf 52232909938767) (lf 7969876220142187741192) (lf 52232909938767) (lf 52232909938767)) (lf 3457357))) (node (node (node (lf 1368199) (lf 102263910383674) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 1026922976333529146) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 1130496975696117792) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676909) (lf 720657311219318804) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 900805693824106524) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 963886874932985940) (lf 3288719403) (lf 3288719403)) (node (lf 131955221430472) (lf 1103503966308384816) (lf 131955221430472) (lf 131955221430472)) (node (lf 8121032793) (lf 7969822186842263846938) (lf 8121032793) (lf 8121032793))) (node (node (lf 3825475605) (lf 8043744281021662281772) (lf 3825475605) (lf 3825475605)) (node (lf 3825655861) (lf 8053932128) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 6789077433839769534472) (lf 5973401685) (lf 5973401685)) (node (lf 3227943) (lf 828759095439196208) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 102262634922038) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 1103486371706159116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 6272559594774731063308) (lf 6913040483) (lf 6913040483)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528777233) (lf 117656200593462) (lf 53328528777233) (lf 53328528777233)) (node (lf 8412670172895966150788) (lf 1103486372243030036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260004) (lf 6272586616372495335436) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1269899) (lf 8053850123) (lf 1269899) (lf 1269899)) (node (lf 3825606665) (lf 918844283200045128) (lf 3825606665) (lf 3825606665)) (node (lf 42336231399437) (lf 1103489671851704356) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 8781532965983954173972) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403111059) (lf 85769021292572) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 1080980466855444564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1103500669115629636) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040481) (lf 7969741127546529169444) (lf 1040481) (lf 1040481))) (node (node (lf 85231410240267290920763402) (lf 1080958476622889004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998013082) (lf 131949852033136) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 119311374647496) (lf 6272640657369000624136) (lf 119311374647496) (lf 119311374647496)) (node (lf 3408183) (lf 909835983359918150) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 126451891093558) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 1130500273559961622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108012517094375590) (lf 8191093036038052151308) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 6346382602072256233604) (lf 6641602571436743295004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 109959619280968) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906480269) (lf 1130512369261789222) (lf 15906480269) (lf 15906480269)) (node (lf 2007219) (lf 6125057705276382412822) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 85770363666460) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 117655798104150) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 134704670769240) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 6789167522324991524902) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263818) (lf 954862083492184116) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819308705) (lf 1103483072902791176) (lf 12819308705) (lf 12819308705)) (node (lf 9224371956382669815962) (lf 7969786148149640167432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 98965107179572) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 8855392020763685584954) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532535098123517960) (lf 1130500273828397082) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8121098345) (lf 7969669061156398088212) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695883) (lf 837755296490635292) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 963882478899740748) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 138000118644778) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 8191183113528157863958) (lf 8523817079) (lf 8523817079))) (node (node (lf 117658348609670) (lf 7822320301741961707564) (lf 117658348609670) (lf 117658348609670)) (node (lf 1098979476296319124) (lf 119854821359706) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976533143) (lf 5682263782215928414216) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490073) (lf 7969849215037097885734) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 1026919679543509044) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 105785658223678075989245982) (lf 7969903241739952013320) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391829))) (node (node (node (lf 4899020805) (lf 112159515148364) (lf 4899020805) (lf 4899020805)) (node (lf 3288653861) (lf 102262635233338) (lf 3288653861) (lf 3288653861)) (node (lf 58829979623499) (lf 1130507970812559392) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 6789140490831622602772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715085) (lf 900805695837372444) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 963886876946251860) (lf 3154468903) (lf 3154468903)) (node (lf 131955221397648) (lf 1130534360165761072) (lf 131955221397648) (lf 131955221397648)) (node (lf 2056411) (lf 738678306798600224) (lf 2056411) (lf 2056411))) (node (node (lf 5973155861) (lf 8486484153190006341676) (lf 5973155861) (lf 5973155861)) (node (lf 8120639543) (lf 8456700000) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 6789095448238279049224) (lf 5973401673) (lf 5973401673)) (node (lf 3457321) (lf 7969885253729721565240) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 109957605818422) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1130514566540247052) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 7231790286609372577804) (lf 15369789635) (lf 15369789635)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 119855223881782) (lf 10805813393) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 1130512368053829652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 8191048000041778364428) (lf 1892455) (lf 1892455))) (node (node (lf 24740152582149) (lf 9329164384) (lf 24740152582149) (lf 24740152582149)) (node (lf 10920940896786848202788) (lf 954873080219074632) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 182524098150412) (lf 1103500666968145956) (lf 182524098150412) (lf 182524098150412)) (node (lf 132507124990128) (lf 909808495569223700) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 1026906484061798428) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 981902373625217110) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522401300) (lf 1130534361507938372) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 1026919677798301748) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148527) (lf 1130484879457419272) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 7453232278088559411208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391803) (lf 972888577166475338) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 8456585270) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1130514567211335702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 747674510937079820) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046286980775231620) (lf 7822194192156302082076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 837765199746654346) (lf 8855473093253559795784) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 134701315325990) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 8191093041535610290198) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519248530) (lf 810742499382820908) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 117656200872022) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 134706147213416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 7305703377987562766374) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 963869282746941492) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752191648) (lf 1103489669972656136) (lf 12752191648) (lf 12752191648)) (node (lf 14832804045) (lf 7453313342881852227592) (lf 14832804045) (lf 14832804045)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 102263909990454) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 963872581281824826) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512009) (lf 1130512368456482842) (lf 13490512009) (lf 13490512009)) (node (lf 1630363545429098570) (lf 7305604288900155785236) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433759) (lf 85769960472604) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 112158642536524) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1130507971886301232) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 7969876227838769135638) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972877333) (lf 900814491930394668) (lf 5972877333) (lf 5972877333)) (node (lf 34638441930775) (lf 1035953265466703968) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 6493920521460625080328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277083) (lf 1071947978162110502) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489084564) (lf 98964503085108) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 1130488178260787212) (lf 14161633475) (lf 14161633475)) (node (lf 122610177982622) (lf 8781623031379431981064) (lf 122610177982622) (lf 122610177982622)) (lf 3539285))) (node (node (node (lf 79174032212100) (lf 116557561659476) (lf 79174032212100) (lf 79174032212100)) (node (lf 3825606695) (lf 1026922978078392378) (lf 3825606695) (lf 3825606695)) (node (lf 99740291179273090748661770) (lf 1130522264463933472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291535) (lf 7453232284685629177876) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456905) (lf 918820094346887196) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 116555346870356) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1130525564609478712) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 792721502327144480) (lf 2007277) (lf 2007277))) (node (node (lf 5973155849) (lf 1026915279752134700) (lf 5973155849) (lf 5973155849)) (node (lf 8120639541) (lf 1035953267077333092) (lf 8120639541) (lf 8120639541)) (node (lf 6510288981) (lf 6493974564656153624584) (lf 6510288981) (lf 6510288981)) (node (lf 3309867) (lf 8191327247407931654200) (lf 3309867) (lf 3309867))) (node (node (lf 10805829783) (lf 1035940071326974006) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 1130534357749841932) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 8191020978444014092300) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 8053850166) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 1130525562193559572) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029808136231) (lf 7305631306099873546252) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 8456585223) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438747488291) (lf 963880279473832008) (lf 32438747488291) (lf 32438747488291)) (node (lf 13758980237) (lf 1130534359360454692) (lf 13758980237) (lf 13758980237)) (node (lf 811091) (lf 6051225692985136201750) (lf 811091) (lf 811091))) (node (node (lf 5704491029) (lf 1035913683316555804) (lf 5704491029) (lf 5704491029)) (node (lf 132503030833297) (lf 117654858498134) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510599237781) (lf 134703462809670) (lf 121510599237781) (lf 121510599237781)) (node (lf 3252619) (lf 792723701350400036) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 837768493180338228) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 1130491476527284232) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558295504352788506) (lf 8781397851398063046664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 1071978764487688286) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 954848891969896476) (lf 4630618117) (lf 4630618117)) (node (lf 6778429477) (lf 8043681238323460374586) (lf 6778429477) (lf 6778429477)) (node (lf 40136939708425) (lf 134700241584150) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 7969786150348663422988) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 8412490002516081475612) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 1080973869785677896) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1130500274902138922) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 6789149499130388987926) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 94565113970732) (lf 1237015) (lf 1237015)) (node (lf 11363446580124630417428) (lf 119855223930970) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881991) (lf 5903588682303826657288) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244303) (lf 7010591501604692099110) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635348) (lf 981883683269722164) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 1130514566271811592) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 8781478916191355863048) (lf 1826911) (lf 1826911)) (lf 3342667))) (node (node (node (lf 319495) (lf 981886982408585274) (lf 319495) (lf 319495)) (node (lf 3691372583) (lf 8486484160886587736122) (lf 3691372583) (lf 3691372583)) (node (lf 119310502109321) (lf 137999044902938) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177957) (lf 6789122476433113088020) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 8043618171436002656284) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907596) (lf 1035940072937799756) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174915785) (lf 1130512369932877872) (lf 16174915785) (lf 16174915785)) (node (lf 7986667575) (lf 7231844337501482516506) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825393673) (lf 954857685445673004) (lf 3825393673) (lf 3825393673)) (node (lf 93696104730989123407855654) (lf 125352782102624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 5903633718300100444168) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 882798992432857130) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 981886979388424246) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1130494775330652172) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338137) (lf 5682263784414951669772) (lf 6510338137) (lf 6510338137)) (lf 3490135))) (node (node (node (lf 109960827576454) (lf 119856096428122) (lf 109960827576454) (lf 109960827576454)) (node (lf 7046897703) (lf 1035930177333149754) (lf 7046897703) (lf 7046897703)) (node (lf 120410416455883) (lf 1130534359092019232) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058031) (lf 7231889370199221420052) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1450129) (lf 954848890963263516) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 8486529211176512684116) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1130514569895690302) (lf 14295916739) (lf 14295916739)) (node (lf 8523735135) (lf 8781478929385495396384) (lf 8523735135) (lf 8523735135))) (node (node (lf 10330573028833030733832) (lf 94566456492076) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 34638576050203) (lf 1080989263351119972) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 720650714149552136) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309873) (lf 972881980096708670) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 116555346772022) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 1130493676355878932) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 6124994649384040972300) (lf 57731139018789) (lf 57731139018789)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p33058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426e142828317614266379830920b60b7437883ab212f00a483b802d0dde03641038203091630bc6148c25186e30f415f86550b2e25c2843d0871859422e07783bca10f319c65f8c4b199a332407582ed010e0414001c4c30b2e000a82dc6f1212d096e37986f104b6422c046905b21220c2484382dd212f08b415d5095843e0224255849f1a2e34ac02083c3001d424e021807aa10f416c84883ad19f2019c64f908b210e0a248348bcca123416c64f908b210e32ec1398bcd00863f22835c1f90755416e845908704b60b4c0268cef20d603448488cbb04f2416a848d06b211f035c0689044a0fb071c841506ba116096c1698cef20fa2f348358c7f075e0a3c67c507da1160134031908ea0d741f4069906b21222f32835d07d01a641aa848d08b009a423e8438076a0fb422c026908720fa3f245e6508b84b61bcc8458091211d422e12d86f32116423e170825b21120ec463f83ad19f2059c0b88c23179a01447f8508d90621d4a845c25b21120bfc37882cd057608b465d8c9f04b642241d6827119f1422637986f105be0b8c0488305207d421e12d86f30de2030c063831b01e60b7c839c2e3207f089c15d425ba0e2334412d903f076233bc1608bf701de41c4668903f076233bc12d82c117ee023415f8c9f009a41cc8288cf9015e0734611804d02d6416a842c8310e791c8e26785d8800706443a987570e361c8c39e87bd0182000c23a505f8eae203c3de503fa0e631fc8288cf902ce05c46118bcd008a40fc03b47638182417c3b150838de21bbc840c08f035d416682c81b9011a2fda83dc6f107560bfc1de5073a0e6018c0698bcd075e41f463f5073875e41cc1d68ceea0e741c4668825b057e327c1608bf720e631fc83d8bcd20fb41fc101907ca0ff1bc41d5507d82b2310a83dc04d20f303b403b507783fe40ca839c25b20e2334406380d705fe33bc15f82c1193e2fdc02683af18fe416c835c16502b2308c8338c42a0b701dc5e649678e92203c3b4425b8de2096c82883ab018e259a12dc25b20d641ca4b3c30905fe32ec677827904de2f3464f8847808e01da12dc6ef108e096c35d86b1018a081c10181ff03f234d46218c61020a416c6958fed12cd41d60a7807908ae154a4b3cd230aba14d44b350738dde1aec3588207040607fc69a8c4318c2165c6958fed1a46157429a896ca0e31bc4831c09120c541be24f84869fb3024c7ec506d8e4e1daa835c6ef0d761ac4103820303fe34d463085c90b86165c6958fed0aba25a2834c04300ed200e4198802a0cf041c0a450658ed603043938742a0c31bc43779060a0c70c1415b505d8dde176212dc6f103be41741d5425384a6005c12d505d83be1bbc06680db20ba1bc437781f103da310c6309061821e06ca82fc82f0e7541762ec8d34a0b7318463f905920aa021c37a86ef0b2e22ec0c881d903ae1d5c02580b30e4612343de8475078612ac68b5059836a06dc0dc8c2317ee415e02580aea0ab1bbc25f84bb20a7348c7f68d2aa0a31bc406880d30755413e378904d818a412e06383aaa093019c823c309208b0894132504384060522820c06300f940fe07b83bca07b1bcc35c86a9008e012430949578e16255a81dc069079240b281cc04908b9263e386898ea06b1bd435d86a9206940de07a8076a06b0fe429250338de21bbc818c08f036540be26985d8a05b1aec35884310866134c2ab502b8d721ac431547938d920fd42db85248e631cc43c9501da03a1e52118c22f04621b12052c5bb014940a60a182611d811cbe397882aa04f06240df50259046408e4198782a043036c2ed501f9fba00ba3c6c8350f19407641a8780a03713dc289501982860d8280bc32704c20d7a40cc8190d4940563ad87d1904e1f423a7c72f0e9d1e763f487ef0f39404e3e687e1906a1f82396c7dd0b321cb43f250118d4a1f944138818a01f1f343ecc8350fb14036378838d071e0ccc15a500b8eb61e164138784a0130c8418c80dca00f00a401585f6814b085c05281d8a00b1b7c2b59003828614da800c6b90d563eaa278c3030569139e27380c909e13ffe363860d0df614927fec4f50a213fee00a802b08113fe6114822707213fde1c683911feb0244113830505693fce2a7854b02313fc603180f700ed3fbe10c81f90769120e1e884829fdb024c26683d109153fae099802904ad0e4637883909fd3153c2ea4fe78192036410c4fe580d210c4370842e9fc7018c07a80788f6b1ed440787489fc30cb41a64fdf819e03540174fdd845208ac3624fdb80d213342174fd9899e122a7ebc06301fa118403c4fd589ae03727e9c6b30d7e155a7e8c4c903f617527e7c0f51f9b07dc10c4fcb81ea3f2603180769f8f03d4031845f00f13f1608381349f871bc4542455b80c603dc03d44838126133424145558ab61ad42aa4fc1977e165c5e34fbf83f608627dbc09307963eda2ebc4c700d211441e484308ba7175c06c85d29f7b07ec7ddc4c90bb13ee603184c708ae10c222ec06301f2117403c4fb7893213142414fb5898e115c2174fb38a0a141c36186ad069a3ec61278247005d3ebe3348fad8d761ab47d5c5bb0df93ea641187f390661fca7d3c46f0b3d3e9635f86b50c5e18a4185826495d72bac57c856516412bae2b4857515d53e8e27f8501005d09b6116830304d93e862e084f90b31) (ReplayFast.packedGroup 6 0x209c412514d8e8603028a5cc53131630ca8a4d1490406262c0a4810717f54526612912517f1451e618898b18a11f3e41987cea28b03dc85651438576330a49fc6f1129226341cc893ea2831c445c5513f86520cea89eccff097a342289dc08f0de20ae415b802901ae40ca89cc08f0d521bbc35e86f113320edc1a781f5021206ca89bc71316d1262e0fe898aa26b023c37786f10212072c0d850a381de428a87dc15902a62ff483e8bd0a157312c32a8c5885070c44855800305060c4485580030e3e32a41378279191643ec5d8428384ee0a0c1478c81174e43ee02390faa267312413b8c509f833f045cd50ab8de20c341d5871f062242aa898c4cb01b944ae17382e91941448e26b85d8a1f30a4c65c471fa1f20c4403e912b22620c341d7912d130a41c485286ef0de241441d580d9040e1a1c34591231856328438f8cb500ba0b9c18990fd897e12ec87e512384ca005c11290fb22462f2c1428c9ca2630c3489683af0dea1bbc35886f10d76075c8988067209e0eac13582650196081c31380170aba02bc88a88c3117622c445c81430b9230f2898cc2b18ca44be0a88c02a25b1bc410183aaa2570c4403e830d0de244a60ff83aaa24f03b48675125821241da891c28705262e9c5d18225222d415e06280cb20ad445688a912317a206dc5eb5123837a06e45fd511597fa31140dd8bd8a1f344541d790fb002a011402390f9208609bc890cbff02a230a2821c065208544768808c66a22f0d2c1285103861a41fa874c06303be42dc00a83af0292261285bc063209e01da4c2d0e9184a0784613471786220bb233bc05f0e821da4060867704c50bb612d807d00be0bb485b80eb222e44744c2808b01821cec38b8733224200c402180470092422483890e304de2f6c648848f013d438e88190e317c1448688b90fb80c643ea4c2d1172232261403e50f184f634a24c2c0030d621ae4319806304b61bcc37780f900ee004c00c8043008e422434b90f3130a43c488fc4c50915447637784b70986130488c8d1d2237081c2ec511980c603e422b807ea22f01f488ac27904f62f2a889c159186d44460ac8c34a21f1bbc6648fed198d44060ac8c2ca16f01f488083af216d4436377848721da1234019809ca217088430f8262a213207c3b3510781d203945c950f1a1e23252882c26f04f22e8a881c2c50582320a880c3af00c643e487dc0f900ed43e6023826f18c543de0b28b9aa16f09e45cf40838dde2efc7f68bbc80fb096c00186f100fa019410183af0756033406d8305194205244c58c4918ca1bd4377802b020e122c60181d7196206dc32a89090b2e43ea03ec00301061c7c615807d03c643da041c6f10106021c0448c49194207fc85b471f81be03a45d3806321f101f60018c2b00ba096c87f82ed01821cfc38f87b300fa43de1d78c6480fb017487f815902a205745d38c031966018c022807d08b2117c7e48caf195a03140648cb9078243dc30c841ca1ff1bbc25e84c121fb32c47f68caea1f7176465a477f80ba03043bf8144a1f303a40728ba720d22f7a87bc6ef0a5e14d42ee8cb4a1eb20d43ca50f38c36187c69050f1857a0afc8388cc8a1df03641d550ed8dde024c7f68487093e2fb2875c0eb01d22e7a874c1e303d23112873c6ef0bb233da872c533162d438e15f8bda946728dc519867114551e0e3c1833aa1c332c430f8d18a1bf20c439a50dda0de2f7a86dc6ef1892316430f8fed18ad436637f8b50a1af03cc86ac04d015d3fa641887709313115c03c498789a63fa24c2c985131219bc4c350d383c206e4060809d21a31cec4178732a19f023402180aea19b1bc453f866f14f1432e032807921931bd4021804503b541be262906ea18f12f42608d188e571edc060872b0e89431638f90c38e7e0302860c0c108321cfc85fc81f0f6542f602f8061195d42ee10d82baa0df0234377906ea1730f1429a841c9fd31bbc7f450b7a0660c1401482baa16b41f463550618dde12f4260899199c23fb466f498b811e41824c3c987131619cc4c850b39fda3472835c6f120d542c607a884686270c4c060471b80ee01140238bfe8007096c001871b06121bc483583bca15f1bbc7de50ad808a01da84bc09312e3131406e471ba11241c418480670dea1bc437783af209e0eac13280cb01b2077c10381ff002e00b410d822503b2122c84b871b18d6313c5f28c87197e33a467081b90b2e0b0c45d471b80ba42b44b8871b057e0b045ed497180ba25c464a50ad8dea07643778be11906312c6338cc9199a0b140dc85971175425e10180cb20e2425c61640038612019c8228002a15707e41de477f8e8e207c39f47278d721ac4263862886271d0c18987270efd42a603b8b9aa14f195461b50a5810e022462550a3811a073482b50a18086426603380768007000c843c30920bf019c13240038de60c24046905b05ba096c3778017005200b483b909d018a03640ef820703f202cc057848b091a06d40018203210d000e01490770436005c379830920b60b74033808905e6426402e800312e2313c6748ce1020a130c2cb865508f2417c0c8509f901e1d5a4b8c285057e1c6c03b8bbe8e370bcc04486ef097a19544b882a30ee21c6c39e80c101d631142cb8c788007321c6238c631932325408280eb00054276184907ea137426c5d6828919a5)) (q (ReplayFast.packedGroup 6 0x44bc1cc839504160ee41db836510b21aa435e838306a2275c2e3893f047644822e3c85907060d6c1cc832b06220c745c585c716f608fc323833b052e1e1c3b7c8130edd171e35486b90de6183a1cdc5c7073519ee406867a8b8f05041768399073b44dc5c6439b8b8e0e6c3778a13146e08440a082ed10b20e745fd898b03ea40cc5fc802902be303450e83b30b86302460f82790bb2300c06d8264873b0504176839b10b2054c0b5914707661e543778a13146e262c0fa9033185e00a413c8c2b143a09942e180db0bb230f21cdc85d02820bb451b839d07361bbc509885b04222e6c5cb898b03ea40cc83e8b9902022e4c50e81550b862ec45e383b30bb2174c5d684b70a5e03943bf485d84220bb40a080f50ec7216437a86a90d7a1aec03b8047009240f41a8852b144626644ff823f02422ffa2e3c85d042205041768859072a1bd437786f1077231145fe898b184e054c5cf80f700ee0054021821383ba06c2108c14105da216437786f10422023c4c59135021206c481981b5038a035c06c81df04021cbc10985c702b201d463c915110b21ac435d839902860d6c5988abd18ca1574212826a8b8f0e541dc86f31726171c1ad8ba70706416c5d18ba905c20b0c49f45c7a2a62f1a109c8a511421ac435d8bd5184e30f45cc808501c6016c03a82130b8e15743b183990e0e27c462184250d111d8e22a8abc8b8f282c1cc8b3084271bbc1098a370b92284a109c6ef072e0e645a885c10b8e1d8c10948a5914a309c0b98b98914b05840ae8b9e914330ec63b81591785227e35886bb0aae30ac6328cb5196614cc2f08b1e90b322841cc8858842305041ca8211184a227c5cd8063008a01dc07b80f50771227e0af815918a231141d98795989e0a4c62f472f818a0344856421182820e5403281070292053406b80d903be07dc10283b918ba084438f8c608423311429780650dea0be438384c31146227c5b485e1041a084462d89290182151c0ec873f18ae012c837881f20f231643d98b9b078a01d420b471f8d261a1a38dc4250ab91c2639787d487070bf482242ed8de23f0c3878a6a82831bc417689e507060db40a0914b18a633c438d8c1102a21c241d98c6e8e371bbc3788a611f86042481982011a06170c53547098de226843798cd70772455c0fa907d191a0b8c11d894882830bb43788383134227941b6886510ce1c2438d81ff07560c2417f8141137641ec669826f1915050637882ed13ca0e0c1b689a110ce219438481410e371bc437a8c5117f60ebc0eb811d11c11c26379912518a20eb46278709188e08ec137871f18920b74184905a8e1344941d68c4f209e411c0288c4904f242a21c1c6f105da279435486bd07060d341a787091376314a384c6f110ca219c8ad43838de20bb4432886722ba1aa435e835122c61aa435e83510de20bb44f2886510ce050485b42ed8dea1bbc378870910b221741c1904f0e360ebc1d68795131644940ff9077075606bc00a830d03ba025403b914921f62e7c0f1815105da355a3cac3ad0f2a0c2418689d100f91e563778a13146e1bc41d58207229e317238dc3830e12216435486bd0e3626641a6834f22b20144892904722663124627827d1fe22e6a38dc3830e121bc41b98c5103fe454c1d580db21cd0e0e3848c53070644e41b98cf08707452c3848383133222941a5916087070d9438486a90d721bcc19483830f2a20d43c0833b047208fc3078a228e131c2438d89bb06da33c24ddc6f113760ec40fc83ab061243a48998c4ea1d307e41d886a90d7a449483b907d069e00a400a908904a141ee1b68ca8937741441de907b05fe07fc1018c51184a0d648228c488e371bc44dd9051075a1c6c1d580cd06120c3403e89d1224a05024e8cc4f04f22e6c87482ec8e3726ec828904f075e1c2411c81ff04063114612815102b21c6c5cd49bb93761c248a58c5322ae335c1d98c6f22aa023c37786f1036627440d7515584720344062915502b21c6c5da49d18dea00a400a810913a209428abc08f0dde1bcc3788311077207d40d981af20fa00a400e8015042e094403b82df176a0aec13c8303195526ee384834b1376458a4e8c2d303b926ee384834b20a226ec047814080fb01f465249bb869642da384c6a90d7a1c241a68351114a44941d68c47189e0a1c62f48a58d7a1aa41a886ef0de2314c646808f021206c4819812b01a2031403b8bb5051a341a384c36d0e1120de38789c28fc720cc3f14709914a0cac35486b90de61c2c38483830f2a20d43c0833b047e183c5bc4709914a1b6c19586b90d620e0c3cc879f104e1eac3c8883706be097413089bb13a21c24335862a93771bbc4dd85c31385229619586a90d721bcc5c6836f114a275c1c18795106a1e048ab48a59142229435486bd22b245741a890b70282458e8a59161982245568aa8153008e2ed20a0c98b0dea1bbc37883af075a07fc83b904f035e0eac00a81dd061a01dc04a9149028243ec1768baca293309c8a4915f82ca2e6285bcc5317f60ebc62281651736011c85b515d8236456c62983af209e45246228159215a2e6a8adc6ef0de2042489281b12066452c0e2812b018a31bc03b81591769456635486bd19e23144892834ea2af0cec11c823f0c1e2dea8aac15102a631bc7e58bb4a2a71bbc8a8ca13146e453e2e18a1c904b) (ReplayFast.packedGroup 6 0x43de0748693185d43662cb90d58caa436263ec677040a31066158281188119de0ac90d50cee31f281fc21505d9278637784bd098244ca3d1c0d901ae1c7a33bc46d0502317c140827304f20d6c17a81df01b2035c02d86f1010e27846359121225e08841bf89e9073e1e8c3d2881f101e1d9c33b826321ee31fa4f0c27304f209f41ad81fb22c2035c4f0837f207e0ecc66088a51915278637786f113c2277a63ed0d518fa43ea8b4c655198531f606b815921aa41ac63e516783f6081c63751658c36341a40bc833102e1a928b1cd0320d631e28b0c2811a65457e15e82a098fb0a0463e515b98ba07ec62249e18de227a42e189e0a1ab056463281fb196a43f406b906b195611b4624808703be0364065805b0de2456c65d86870d16435465082b7057a0c7465280e905d60c4a86ac0d702b231948358cab05e203648ad8cbb0d0e1a2c0fd8cb521fa085486a8ca50766057c65450d588da312404381df018a032c02d80e906260af416082bf17be4354640515b82b231940fd8cb501ae04fc8358cab0d6211b462486ef0de21aec383915b19420dfc4f48a650b2e32c40a18fed0aba296a8adc15918ca07ec65a80d720d632ac383846d1892036406586ef0de20aec0168227091632046588597142e0d5c65483b3050a32928acc27922af0a04676515186fe0e7a8a1c0d701961bc410d8221228542de01990b6a1ef185c34450b78372026a5feccd1114a327a423c68919dd11b60fa846d216e45440fa81ff01b2035c5c5915717fa211c26190550d0e1a4c1dc4bfd811202140458be110bb41bc6644847908e42dc0fa8b8b21ed211e85b81f503fe262c0ef80cb00b61bbc378885d02be211c0ac8c6d18de456c5fe82f10066042406081b10e7606d4417873301360af4161915918c521760fa806b01ce43ac070885d18d5457617882e719ad456e5ec913517f921760c0814103ea036406b80e717b241bc42e8c74a2b308944cc9116a2af080485b81f52289455606c80d7097212f468e8d350c4f189c34451538caa349a8a8c15918c943f637790fca29f0be4668485d8caa21728a4ccc306ae330287bc15918cd43a60ac8c7e993b0a141498c9ca16f262c62090b7052630ba873c43f0831434630b8266a16f262c2368c2b01a20e0c614828d188111b60c0814103ea08040ff898b03be036406b80cb00b61bbc37890b721ee309c6198c3d01ce0bd4868914921ce43a40608bd50e761cf439f8033105e20c440f87330e321d9c1398c29114a30b4110846d04c606c430b81b50d12026c621829d0e0e27a28a4c1ff228f07d41dc514582b231e289cc4c320a944ce63a8fed18e543de14090f6a25f319c4528c62a243039c63e50f783ea056463e50b7a16e43da87dc2811a0d43de0fa81ff0772262c1008c3d21a207fc61982f503ea309c07381810282077c06c80d70196016c37786f121ce030439d882f0e6643a45ea8033108e2fe408481b1036a027404d848d057a121c89d8c37185a195438f8c4288db262c0fa8c2701b2032c377802b02020424245800f17f230dc23681bd013943a64c581f5184e44d40b28bf8a1cf02240428c2d1f862f52868c6ef097612fc61b8fed186942de0fa81ff06b642a60ac8c6ea10b1bc417f9128a0f7003c06090850e311dde3a182a10fda1dda81fc6f1190e32fc048903ea08f411c63048a5844e229282dc065040a150c0a5504786fe3342822c48b19c140f611382dea04b0bec65047b78f521eda7e1c08d0de20b3c15b4cd3a04a44fa63bd0d1018130ee1138250981b1cf40604bfb997e0dfc66b4b8b81220842598c3ed1f6122963788091059a0ae2423c153108d228645288a094d7041c8214a2386fe063a505c37f054127fe3898aae93a313e42e0859a9377019c1c147278cfa1c9a3c1c8330f052686819810903b9266604786f50dde1bc400a8051009a06c40d981f503b924fe37986f105c60b84451c2fb05750846378821090bb1c7c63f479790661e5a42cc80f0ee906be04786ef0de206bc37a90330212077404a898b21f62fe4423c165184d1d8e0318045206d1ce603191448b8f1ddc3f68738873724242e1890e85db023407882d321a9084611683030575050637a86a90d7a05041ca82ed10b208441cd820b0772171c5fd81d70ec60e64494911501e204740b289d71736211c1a8476382820e541cd820b0772171c10886f503ae235488a80f117f60bb43b190f68b8f05041ca839b04160ee410882ed0dea1bbc378808f0b8e21744518201035e077404a80f1127e1d8c87d8b96927f050417682110736054442e48a382820bb4108839b10ba171c8a98151183d21762e38a370dde284c4c5885d0402453c61e485d931624fa392c777001e1fb4392467b987a1c1c62145c79316023c1ca820b0772216435486ef0d7a0e5c1cc88a30b8e266406b80d9040230f442e8c2b04d6416c1c182650c2e30b41a88c29005a086c4eb823b091626341518c37063a1dc425d8687106219ec621485d9316171c4cc80c517f20e64047839504160ee437a86ef0de226840d881dd10b6262c026885910b92686062898b17f2023c00a819710b624a40de8bd505a602ba4ccc98b0b8e24fe5fc808f072a082c1dc88590dea1bbc37881af2066077400a80f110bb01dc8af485b985209d4620480d85fa09922e3c98b06b6))) (q (q (ReplayFast.packedGroup 6 0x364062805b037202fc25e90ed222502fe0dc80bf030e0624378905320b22fdc2388467057a0b4c52482a5193e42543b98c29903e1c7260bd10f097a334223bd145040a081c0008b8b233211dc5fcd14f231511de8a28205233206240da9185108e11b40008b8b214a077c06280cb00b61bbc060873d10621d4c3b887bb223a2fb47f68bf918fe459c63a90450caa11dc152848d01320af405a8bd897f306240da8205108e11b40008b8b214a06dc0dc815917f22f541768c2897db06d463981b70372305c5f682ed20ae457c649511d80022e2c88e5145a32e466c8a28c3ca337465c377859722223fb48898c74a223461488851998002461406c80d70c4e44468888c72a32f0004423918522aa2e2c8c8846d214a077c02d86ef0406464c1bf82f10182466439e88310ea61dc43d1818f00120aa48cb8d1d1a6a3fb48a9519788da00045c590a503be016c0608741101e1e948c29196a2ab036406b86ef0e3e44e468e915522dd46660da8001171646148c8820323260bc41bf846d214a077c02d86ef01821cf43a08831101e1dc43d287a32332347469a8c791fda06dc0dc8d27183e2fc432a9057057a0a928ccd19305e20dfc8cbc59720a6465638383a0a0a71bbc82951938dde33f46818fed0b2e33fa8c8d10f0b2e33328c7c65519fd46360ac8c32a317330c1798d0898db096c179911c91b731b40ac88da8cf7429437786f1231629940ca81050cf5462e823837f185a333438385350b9d46262908592a30f12342434c29985a2f54614905722bf087c8af51858f46000420980d701a21ae4358862904d5460e35d85bf0d62104c2ae86ef0de2299452d85970a6a30da8c0c001171611b48bfc141215631828becbef17ee165c23dc65508f544060008b8b2201242e37787070b2e242a8a7c2f1229d434639f881f0f660efc016805b087e434420c47a38f46211a880c205220145ee2458cc8a2f30ecc6785177840631b6636815f184d32768b38d0303f231e2618c15922d5236e0b88c30908f32744238cd703f2080c6358159185d211e0008b8b193a32fc2368c4f01b2035c06586f50dde1bc41bf884720c233bc343862719da337c22284bf097233a467081fb090e41bc63584df03b22f940dc88da908f00045c58c9d197e11b4627837f01b2035c37786f1108e337c7f68ce10c4e33bc8bac6550e022a12822c2f106fe002c006819508e60aa2423c46d00022e2c8528c9d197e0bc40ef805b01821cfc40f87b301b2032c3778ced088a211c20c83bf078a4112423c0d901ae185c30c884684cb00b413251738a6a1c1c52d51718e56106a4f0c4bd0dde278426184c103f642ca8b7cfed1a4d431e8638d23097234aa8b5cd03040a30ca87cd06f19fd423e1498ccea0ab45741758cc2993b00048478c9c8003415400090f91949000606c80d70e3e00028b0c0e90d2631aa87dc20d0b994156000827905021e8c6764c7d8dde12ec25f8cff0cef3fb467e40018cee080c000806f80de0bdc17c8caa80df32ec17a8d08800343ec33b81f7040631f406b80cb0de201bc65d8c7f1a1234d40008cd10576089c1398c9e800311b4630808703be016c82a80c10e7a20c43b8875301b2031406586ef06fe088415082bd20b2063c0c980010b2e34ac243848d21a6439e8378bf680df43ec33b820318fa11b4377806f196a340c62e9161199a0dfc87384bd098242ce8598d26a1cf4584666822108da317404381df01b2032c02d86ef01821cf439f8831103e1dc43d982a90caa349c7f6848b1a3a0efc1e5861f21ce34428b0c0d701961bc415d822704e63262037c67703ee080c03783b8a1b3165c670406f898643ec23681df01b2032c02d86ef00de050462490d9214a312c85580c10caa3fb4245873f21b6315c1df83cb103e31543d990e6a1b311b485bc8a504e6311a037c4c321f619dc0fb820303be035c06880cb00b61bc404380c10e7e1d0440f880f0f661fac03790d9216e31bc63a8c670e0e165c15d85cf005214bc0a650b7898643ec0ef805b010e030439f881f0f6601bc86c8741101e1fac39d882f0e6619dc10180d701961bc48b0916f0e0e45ac2cb8cc9056e3f0c15e90b717dd45be04380d701961bc466182b71f860af485b8be8a2d719dc0fb81df01b2034435c86b10b9e173429785e122d6331c665845522db18ac21a516b88da035c37a86ef1f860764106890aa2c3130c87d81df00b6021c060873f103e1ecc03790d90e82203c3f5867704061ae435884130c6645846558cb10e0e165c2f185cca2c3130c0ef805b010e030439d882f0e66035c06586f10c3e44cc15b8fc3114a0af413990b717b544ce3778cc319921c1c2cb8b4aa1b3036406b80cb00b61bbc3788465091600b41df83cb05763314650912f221d01be26190fb03be016c04380c10e82203c3d2873f103e1ecc39d882f0e6619dc0fb820301b2032c37790d91fda121c245848d077e0f2c837913317d601bc5f681b922192fae0438cad17be00e40dc809c80df021c02d861f083201bc21f90d317d544ce02d8c6518e631c4897c61f21cd43660ef86ef225e436467f512f8e0e0dfc1d04c418dde1bc46208c6ea243195453050fb8cee07dc1018c7d08da035c37786f101ce03a40708c4518de31e463f8c6b17b23f0c8378c67188331d41bf86550b2e298233bc6771881) (ReplayFast.packedGroup 6 0x2fc07080e90002036406b86ef0de20e0c0fc81fb017643b423384770e4a01cc6818d271a6a0dfc89040738e4a119c05f80e101b202ec876838303f21bbc37887a314c229940398707231d01ce23386f10dde1e8c532807314aa171452e40738002119c1c181f701ae036405f80e9017611dc69181fb0dde1ac437886bb0aae11540398a3e8f471c9406b80d9000202fc07480bb08ee119c07090ed070607ec0fc81f70dde1ac435d837f1866342467f86550f46155c8728d008f470e0c0fc80d701b2000405f80e9017611dc392837f1a1203848768cff0caa2fa467e8467018a1bbc22a8aa509d212ac67d844b1a0d1c9606b80d9000202fc07480bb08ee119c1c181fb03f207dc5c580d10dde330c6638c2d199a33443838725163614cc6658455155210bc1e48cc50896333a392c0d701b2000405f80e9017611dc5c58cd1070607e466181fb199a1c1c0fb8cc708ce1bbc35886bb0aae11540398aa888ef1a1c313869319bd119e05f80e101b202ec876838303f607e40fb80e900022e2c06b86b10de21aec8c991910f460dfc23382a508ee349c38387250aae34942998a5a8e4b02ec1c181fb01ae036400080bf01d2038423382a503f2464c87684771a4e1c1c5f78d19171646441bf80c50de2115452284e9095634342258d2888ef02ec1c181fb01ae036400080bf01d2038423382a5171646440fc919306fe07dc3d185970caa347423b81611a5911de05f81fb01c22fc406c80c50de2115452184e9095634442258d3288cf11dc34340bb870607ec0fc81f7017e03840008b8b0dde1ac437886bb0826157439280bb13c229241bf8a6114aa299458b86550e0e119c42e8c3c962f34d429a8c4294931aec35884130aba1bbc6818c331a122fa429a906f231e2c5a4f0c6bb0d62104c2ae86ef198630b46668cd10a6a1c1c58d40bb8e4a1aec1c181fb0d6207dc209855d03f202fc07080e900022e2c3b987a3108e0dfc42e84670b2e02ec674485da1ce217446dd06f17e12176378917288cf34ac6938707230502ee0008b8b017e03841c181fb0ee607e4423837f03ee1e8c0828725017611b485283c50b2e34d45f8865508ce40fc64c48479a062fa42cb90f88f47288c8378bd48ee733345f0859710b91c9635d838303f61ac40fb84130aba07e405f80e900022e2c06c80d70dde1bc434390f70e4a1a4c5fd8ce90a6a2952392c0bf01d2036406b8687070607ec07084778d262f94674906f21b10e8e3498cbe870702fc07480e718d60e0c1d69176870702fc07380e117b241bc63a80011716319c1d18c7f0caa1bbc3788c6f07060dfc1e18a6118e211ac2558a48870702fc07380e117b241bc63a80011716319c1d18c7f0caa03a463580bb08da42940688c6f18820dfc63c8205184e0414233838318c5119e02d8037043e1c9415443a3817e039c06c80d722c21a1a05fc00108da036406b86ef230a02fc62b8fed0c4e460205fd185108e11b40008b8b214a077c06c80d700b602fc23b81f703f207ec233915501821cf43a08831101e1d4c3b887bb0f4a1e8c31386ef0f463fb41d18773212a04140ca837f1a06435467f477398861dcc68443a3998630b46668cd10e0e0e8c1d991488f4730d46638cfd0ee704141bf819488ef02fc8c2846d00022e2c85281df01b2035c02d86ef0de21e8c103820508ce236c5f687731fda11dc618875310621cf44f080c0986306440c9810506fe30ca5f6c8db0f46081410380bf230a036437786f118da2fb46188fed13c3278489e837f14ca298433a90e8986331cc86381b921d92fb663688db01ae036400091850f46081c2338205017e211c2368b8b214a077c062805b0dde030439e88310ea61dc43dd8c3117da3fb484a8105032a0dfc8545095986630dc82cd04508f52fb667e837f17d931b623b87a291b7035c06c80010f46189c3b947a3a30a00045c580d901ae1e8c46d8467040631b246dc7a30002211c8c29155017e11b45c590a503be016c0609059075a080c46d50598e82203c3f5873d10621eec3b88753214a077c06c80c50dde41640c98191001617841bf8cfd1a123fb423d8cfe8bc31d0440787eb0e7a20c43dd8cc3198e443c6338ccd19a211d4383848d0b9a1784665845509d141660ef80c501961bbc0da87451862416467e8c6f1fda06dc0dc8cff18222fa432a804b08f2123405850598dde1bc41bf8bed14ca29847f690578e0e454a618cc7f1a1241641bf82bd032a002415047459986319c6668cd10e0e43ea132c745018102fe8c2884708da00045c590a503be036406b80d10196016c37780bf03f207ec8c98467232245540608741101e1e943d182651fda0a941bf8c17232a349a60bc37f0de245d2511cc3d0b2e30da152cd350b2e414a132c6ef1a3a165c68c8265091502fe8c2800101b2035c3779145040e081423380bf0ee63fb431389e102b20a924f0cc43097a30da3b9c2052221119e23382f105e633f43138d0888cf2e2c6618cc70c4e453a05fc0bf228a0814103918508da00045c590a503be036406b805b0dde030439e88310ea61dc42338fed0c4e11dc3b9818f0012041415490a718851dce8a28477040e16fc1bf8c3118dd11de0008b8b2202319a233cc35198e33f40828a22817f45141028477233202fc152c9e118fd02fe0008b8b230a305c423846d214a)) (q (ReplayFast.packedGroup 6 0x2c6c30f8ca500fa0a3c65443a580360f9c02d9193195644bc67d40a181261bbc06d848b07960efc17286b11fda1ae4319913903da021c02d86f106fe028406080e121da439c3838a7f0c3e4372050c2e50d621ae431981ed0de21d0440787a501421c1c1d28a7f04c2296e6578a558c3232e2050c741101e1e9439f881f0f661ac435c86332272016c65d8d231a2e028421f85c9082d290e38e800114861e8c3474a43806e006c52183e705e61bbc38e8fed012644e40f680870002016c060873b0e7e20bc40f873314aa2f548378fb7098a121c245848d00420efc06e8a5d01fa187c5f58c6494ab1eb438e47a381261bbc3d14a4380361ac4377871d1fda1ae4319803700021bc41bf8a430e0e29fc542866d1512278626289e0948725c43d6c6ef012600043d1c4c501fe1dce3d1848a81431bc453f8261074900de00086f1006e02845c58cc306120eaa050c03701421dcc18282fb195609e466b477381421c7404986ef0de2290a393c66f0ce243340c4891e87cf096c68440a1806e330c050803719860bfc52a40a1800241fa01bc71d0126006c89c81ed010e016c37786f3006e036c1728487091612340168019077e0f2c0508b8b05fa46446628cbf007210fc07487730182025439d82df105e1ccc3d6809f07ce438c2fc825481431c7404986ef006e036c245802d05ca034c378872705f60ae4050868fa0de2a92050c2bd00361ac4377871d1fda024c245802b227207b400086f10d7625c4383906f014229c42e08a5b02921572050c08700b6030439d882f0e66024c3778487091a0624050910d17be2f9430f868e92e332ec13c8cee8e4f006c668872701c21dca01bc71d0126006c89c81ed010e016c3778971006e019c5c59191229e03047db84c5198a434424549718126000437880df01c21dcc15d801f12e100de00d839500de1bbc38e8093227207b4043805b0de2030439d882f0e6600dc3938a43857600b488f486d8066027a393c707003644e404381ed072a01bc02d80c10e7620bc39986b10dde1c747f686b90c66024c37891911942187c53f81890ee613140199187013900de04980870dde1bc466882b705760af401682270912327c246849f006e027c5fb471d8b2e1c743938cff06120bfc52147278036165c695872719921c74172913903da021c02d886b00e20302435c70706fe07b43a083a1901e1e941d047438a5e053a393c01b2272021c0f6871d05ca016c2cb82fb19c203a40668211196234ac1828cff0e0e1a3c30d8d288d1f03043a187ed10221a3c33c471d8036165c69580010de22f643938c3119921bc41bf870710da21ac06e80ff0e391c9e00d85971a562f6466482f3227207b4043805b01922fb406080e701d2038463a8ce117de0ec467f837f0e0e1c9c1d98cf306460b4c1448c948e4f131c68c86f10e4e34a430c8a7e97db006c2cb8bd9199200043788bed18630eac67f4bed8e82203c3d28bec984f34ac35c86b10de2309a5ecc59717b1309e31990e114fd2f66378809117b12fb6695837f03da0bcc8ca4bd984220aec658822704e6325251fc09309a21bbc245802107470e8c343401b803628fc180830b19d2291613c8cb4947f132c00d86870d2633a41498d328e4b0a4c683401b8e4a0c2c18082e501b603342cb81ed0036021c3778a451fda121c837849909160efc5528bd909be28fc5f68d0b089634825f6c445087e34525ecc6810c2e2c6c5eaccaf04f2337a58dc05b097e431452e4aa581d203845f24a5d80b61ecc20c843f195a09e466d4a55997e292613c8ca0948b0c2c1808a4399c2290613c8cb08e4b165c00084cb0d0e1a4c39289e18dde278251fc6f1148a170c52049e18126122c01083a290bb132c34386930e4b33841498d28853f1bc404882bb003e0a7a38ec39501fa0ee21d1c6ef01261c94243429f8de61bc404882b70576037411383a2831b105c05fc52f0295006e0c680bf0036034c186829f1a05006e61e801b1a06056463c83af02be33da00dc6f106fe0a7c666801f00360aea05fc1890316021c02d80bf0e3a0b94180830d060e211c6618c7d19ae038401982c118ee026a38ec4cb00021bbc343871d0126121c24584e30f47008406e471d817e165c0c68a2319fe05648358c7488cf0afc14140bf8b2e1bbc378837f017e007c00d802101a6035415d917a831b00043788065031a0a7c42e8d02853f000437986f106fe33340488307056e0aec11384cb08cd063603280010de202fc0c6885d2325063603280bf0b2e06340c4818b010e000402d86ef082612fc3d184cb2206211c67f80e10066024c243848b091a0efc04e87370e6a207c418871d0e7a003c14f80c090bb0c341d547a380ca000437784cb017633246618093090e0c34343872589c60372236c0f1211502fe2cb80010de61bc41bf80bf2322024418382b70576089c1c18d19098e119e34380dd0d260e8e07982e287071bc40488307057600b437784d1091502fe1bf85970312062c043800100b61bbc20984bf017e03f426580bb19921dcc049848701c200cc06e848d013a0b9463b40bf897e104c2cb808700b61bbc26580bb1992319c3b98093090e039c019848d21a60b9417583a30d0d02ee26586b90d620244108830700e718bc344400181ae036423680bf01d203840008c4f17ae41bc38f91808003) (q (ReplayFast.packedGroup 6 0x16c33b8b8b05fa409438f8bf90182019c00d80010dde1bc4108876786fe21843b350258cee2e2c043805b204a132c5fc80c120a6132468150538e7a20c43dd84cb0cee2e2c264868ea04b19dc17e8b8b0036021c000805b09962fe4060873d10621eec812904599860f9c3d18d0119fd4096043805b0182006c37786f11a4a08463a0880f0fd6006c37782110e0e17343898b549a6725bc67f4d1d9716006c00086ef0bb234425ecccc70a9e14fc5ec8c2c9a231bbc3788d1d199a34d47f6837f2242349a685c73d10621eec33b8b8b00021bbc2ec868f8036021c69a8ccd0d1e349c680c3c508f5324e0f581ed1a0519de00086f1074219da3b3c0ff01b919de00d80010dde1d9c07f8c93096e1c7c89e887b0ced324e3b380ff003600046498d0318e6132438f887b19fa261c8c64c938ece03fc00d80010dde07b4649871f07ce21ec67e80691fda33fc4b780dd05f634024b7c6ef012245a443f487b87ce32ac37786b90d621bc4209861f0c6621e443d8b4514be2d2c06e866f05f62d1c6618317053a25ba649c7671956021c02d84c5098e132c67f8cfd00de0f9c1e2861f01821cfc40f87b3083211146834767803600043778767096e176425b86ef192644e469a84c1097a45bc6884c93896e1c7a3b3c8650ecd221618e82b68ecf006c00086ef0de21d9c38f8c93196a32ec38380ff14ca221444380dd06fe4092649c1eb010e016c3b3871f00de03043a0880f0fd6006c37786f11926104c7f68d0b1a660dfc530905714c934ce03480011a6640fe6668fc381fe3452699c06903d61c7c00d80010dde1ae4358870719e6221c2e6852f01fe037417d8d33087245b2699c01b0dde2aa422a8ccb0ad22d52485c1b91215342e0f5808700b6030439e88310f761dc43a9801b0dde1bc4108905301fe0dfc110904508ea21840c982a1091a02640da82bd016a2fda649c01b00021bbc35c86b10de218cc6888d330c3e21e45a28a5f16960dfc383866f199a342c5a3471f86021c7a3b3c4cb00de1d9c2638c928ecf006c37786b90d62104c3198767196a32ec52ac70714aa2d2a3b3c1eb010e016c060873f103e1d9c06d80cf00361bbc3788d330c3e297c5a5837f07321c1c66690bb04c534ce00d86ef0de234d41088d2586fe34863818a649a2f20c43dd4d1581220bec06e44878126121a688c6ef0d721ac43788d1d1a4618cc3838b4b14ca2d44442866d06fe2d4c6638d0b85f61bc404882b71a130c7c06e4d01a1aa330a679c7070b9d324e00d86ef0de234746578d230e0e29941bf8cc7114a09cc6494cb399421e945ef4cad9976187469c4c7d97d21e946614c738dde31ca039c41300e531ce7de8c6e80e71ae4358807298e31bc40f083ab18dd31b63778a818126122a53dca7b150a19c45404a7b8de2433453d4c6b86b6318e32a89e49883019c17e80dc97db1ae43588bec8c4f0c2c3134c318dde000425b85d8806f07ac043803697fb134c26b8d2297db0c040394beb8dde00043914bd982c2332a5eac00120b92c6e00086ef195e261c2698c2b0bba14fc0b08cb294ff33940b08c2e9487024437882bb044e0a1464048db8dde40ba00dc01b10cb0004431c6ef1f7508466688091042232ec1398bfc8143000405047ad8e3a02ec663471d882612e405d8cc8853f0bac17a8ca4830f0c1c14f40a18dde448a01bc10506b61dfa00dc01b006e02840c3868f1a061c743d6468f90c6021c0f5837f0d1d218e07088da8d1f34d417986ef1fda3474260809300b6030439d882f0e661a3c674906f098a0e945f8468f8dde3fb45218d351a3a1304179805b01821cfc40f87b30ece1a3c69a82f31a3a1304000805b0d721ac43788cb50c66088430f826310c6106c1ad852f029e30f20c3c037014233340498211196a21940c34a438dde3fb468e843f1f6e3442432c00105f61e8a050c01b006e34d400086b90d621bc469380a101be039c07480e118f233a45f883b1011a340c3d28ccd0caa0dfc4328a4305fa03742638d1d0c5234cc52ec61914f1290e69a8cb51486186c6994a438d721ac4378862b14f121b665a8d350d721ac43788d1d0c66211e30f8a788f4b0bec7e140a1803600dc69380a11a061e943d6ccb500060eb41d88cf702e231e23d2c0370e3b061c235c0010de20e8617f83aa8143006c01b8d3501422e2c60b8ccc8143006c01b8d35097a021c0f5805b05f2030439e88310ee232d40508ccd0caa0dfc11082a8814300dc65a801b1a6a12f404381eb00b60be406080a1030f09e467440a181221cf441887190e7620bc3998037010e016c37882fb1f860adc15d8bf1057a086c019886d013611ac0c3800e806f006c000871d006e02841d087a501c2211c18487a300051e9601b801b0e3a02841d083e705e6024c89c81ed010e016c37780c10e7620bc39987a50006335c5218846874b0b041d247a58e3a0284347c00105fa1e8a1d0c1ed010e0dfc3d282fd0d1e1e9417e82f12272016c0608a5d0e821c1c1d047a580e20bc489c805b01821d0440787a50f5a465452ed13905e2016c060873b105e1ccc67780930dde439c521c2c1098a0e968c3886c814300dc38e801b148602841d280e1108e0bfc34743a580361c7401b8a4301420f9c04986ef01b6122c1e583bf05ca3fb489c81ed010e016c060873f103e1ecc1d282ff17aa) (ReplayFast.packedGroup 6 0x463087a321551d0e06d80010f461d0a42ec53516591d0e05d80db019e000437786f1105e262c0d9802902120aec3a1468f8d621ae42098633199a1c74347482f800605046308c49216e42aa3a1c003028219ec399865508d11cee32a8c2c8e67310c392c153184511a62348c368e3f31fc83e8bf68e3b334430f8ca08d1f33446508c2d0e0e0d6c518467b817e30b233bc2f5194119d68a58c530dde1bc4047800108ef06cc084815318210846047908303660074084821101b911a60a98c18842303c407d81dc8327262c61686ef0de2023c00081b3021202fe0a98c048177132c38f40a183de07cc61e898b18b901f665583e70dde1ae4358863319fa187c5a2401b8dde1ae435884130c3e18cc43c8b4b0e0e40fa001c071042201f400d80a104b6000c05d827921fd028605f801b80fa084400d86ef0de20284234913908ee0dfc5308a650cea064a23bc07d08d244e46188d0288d3028403e84b7000211dc0338627061628fc2348cfd097233fa234c4b70d0e000451f801b0dde1bc41bf885d14c2218423480dd09c6291a23bc2110dde061c33b8a4508ed19de03e847704f243f223dc2c1128911de108807d0dde11dc4c884bb030e33a223bc07d042212e425f8ce117d633a2050c07d0422028489c8477098212f461884798dde42ca23bc6ef032734d40c3cfbd077102ee8308cee814301f410880010176061c88784bb014233320c3c4bf0e3a2fac66640bb896e061a03ec2110176064c23b800300f911de05f8192874b132c34341938176084400d80870002016c377886508ee2e2c82a80c10e7a20c43a987710f7619dc33d83a503260f9c67e8fed19fe25bc32a847b08f2002c006848d03220a8c0da82bd05822fa407980b48327415c82a8865010e1bbc378837f14c221840ca81930012040c08281b505420af416082bf21da1d0c84a90530caa34444c38d18874b19ec33b8865010e016c05d821108ee2e2c82a80c10e7a20c43dd873b105e1ccc00d86ef0d1e0f9c6808cff012641bc26283a517d11a3e33d867710ca021c02d80bb042211dc5c5905501821cfc40f87b30e7a20c43dd87710ea6006c00086ef0de20dfc5308a6510c206540c9800b0012040c0da82a1057a0b0415f87250e86414c339868f083a21fe29785dc8e87308c5fb8c9f00a22922392c6f10dde006c1bf886114ca021c06484c9098a1a3c8be8707015e308c0288c9e8cf719dc432808700b602ec1088477171641540608741101e1fac00d80010dde1bcc6688cc30cf6415c39285dd1a221c1c34b8ccf0d1a2d4a392ccd1003614bc5ec8cf31a2119ee23b8b8b198619dc6688865010e016c05d821120aa03043a0880f0fd61cf441887bb0ea6019c00d818100021bbc1dc8fbd0cf61a3c3a18cf28cef2194043805b0176084423b8b8b20aa030439e88310ee21d4c33b87250616019c00d808700021bbc378837f10c2065400482a10582132c06e80f305262fd233bcb8b211d11de05d888712e219dc108801b0de621fc65d8b1b08ee32d24b8c6770176104c521897106fe221a4b8c6b10d7218cc108801b0dde1bc45308a6514be19cc4b84a4981e602ba521c0bb110e006c33b86b10d72104c31980bb0dde21fc65d8ca114862f5452a8cb49487036c521487f84f202ea33bc8650176084443f915d0ced221e13c8caa90ff132c05d8211110e2922432c1eb03c231cc64946778036021c02d86ef0de2030439e88310ea61dc413c8cab06fe21840ca8193001206d415082bd05820afc5ef90d7190102ee10880bb0cee000c8ab8ca48cef02ec05fc001220502ee108801b010e016c66b81eb017633bc17c80c10e7a20c43a987710f7602fc66f89910cee2e2c82c8cbe8cef131c66b8cef00361bcc53f8ce908ef1c1c34b86ef16a21ae43588b530cda18ac5a540bf8422335c0f5808700b602ec67782f901821cf441887bb0036000437780bf171632fc33b8fbb0d1d02fe432887e8177084466b81eb099602ec5c5830b08ee32fc05f844519d902ee10884cb19ae07ac00d80870002016c37786f1053e030439e88310ea602ec66f818714fe2fec6908ce88177084466b81eb0036021c20980bb197e2fec05f81950326110c21f8101020606d46728cdb1812014c2908134968f0dfc1ad89de93231bbc4c8407d851e09e403e8ca894ff000437785dd0a9e14fc53f48878002061a43fc4130d621ae431986ef19ae32946778ce910bf1c1c30f8b4a817f021c02d821122ba030439f881f0f661cf441887530536006c00086ef0de22fec42f81950202002c0828417017e30ba3b3c6ef16a62d343398b468cef335c8298cee8423006c00086ef062219dc0338b8b05fa084425b876708ee31c41f380ff01ba221c33a887e98e344e400d8c311a211d9e25b82fd08261e8c38f90c6842319dc17e8001042207ac63883b1215e324a108c67705fa000437883ab042219dc17e8b8b00ce0c4400d800120ae11dc6998d1d0ece4172699c3e701fe1e8c69980dc8ecf1bbc3788766a0bb1bbc6688cc30e0e03fc44380dca0af13242659025208a415c8298d10a0af131c67e50538dde1bc41bf870714c9411626584c71a4540962638cc6842319dc17e80010de20eac1084d0b8182345c39e42118cee0bf45c5801b010e000402d90250e3e2fe4060873d10621eec8228d0b010e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc209837f0bc203dc04b867506b6305c621446b88e6344482983b308d511ce2cb8a2306b632d204bc37f0dde1bc442a885713be279423885970e3e19542398105197634d45fe82210bba14bc01b81450e921d1c407881f0e421dd43aa800f0542063c0188097057a06d40578bf6891711e405d917f0d62000435c86f10c6619ec5da8cff195633f41f3806301ee187c32a848b00f919ee35880bb0d7218cc23c917f00161bc41bf867b196230dc69590e106b6278a33dc479017645fc43183be8cef1bc41ad8c3518861c7c4234675982e32ea2f0c0010de22e9c5cc8c6b179911e605d917f0016330c6508c2d19a20d6c108841311b611de3778ccd232211a63838a168423334435c86b1198e18cc38e87011461064e00086ef0de22e9c5cc8bb51f822d1a005c00b017645fc1d18211001602ec8bf846908ee261c20983a301ee01cc377847919fe31bc8c983e70caa115c8658193121206e45f44479930e104c8bf90a50bc2305c6588c7508f2017c89c886b08ae03040c980e317dd17861bf8987082603dc37786f118fe0a9422b90cb0326237c2e7c1b917ed0846032821088ef1ac435c8633074603dc03286f108ee33fc6558cfd07ce21ec30f8655091729e40c4891f219201da23bc6ef06fe11dc6958c270e0e176469344778dde17641dfc37f0de20efc32a8a850e0e21b21dfc6b10d7218cc6918d350b2e0efa235ccbb06aa33e2234c0bb0016132422cc4c708b233fc6938d2b06fe1c1c613445988b2340c69a837f0caa21b222cc6b10d7218cc2cb9057077e01f432a83e6877f1bbc378837f20a632b452f43a380021bbc35c86b10de22e9c5da8bbf179a0dfc32a8a611f82261c3198847177908460a48015206d06be2cb80010dde1bc46928bb48017002c0008ba900ca40dc8648fce8037332466884bd1942017c377873f0e82207c40787b30fd606bc00d8ccc835f00045d48cc919a212f46258cc30e0e165c0c685cd0b9e15ac7e78ccb08b2432a0c6ccd10d721ac466386330e3a44ca005ccc90176334425e8ca100be00045d480f71896019403990a518ce063400580c101c641a45f04193808603dc032807a8017334425e8ca100be1bbc39f881f0f66002c00dc9870bba331c29783c50e3a1072005c741101e1fac39e88310ea6334425e8001175203dc6508cc3199a165c3a281910036002c2f0418d99a21ae435890250992131c38e8ccd0c6644ca040c049010102fe021907880e701cc17882ef195501ce33b8cc2806b0a840048221032a32c42cb8cb48007135c5f64001800200d484e80030126000437786f1031a06cc015848b01b606ba001c0350006000484e40038006050405f8035031a06bc182830d00e6096c0c98655148106be000803520d606ba0c6c67b017f11ac01ac0030cea084400180010dde00d42348067171611dc1d180bf0e46028205fc6ef1fda024c00180010de2063405f8c56831b1bbc04980010de2063405f80030002016c3778c4f184a429463080e90982030439f881f0f66131463683bf0796315421f84170a5e14d42ee8c5c831b000c000805b1316313c8528c6101d21304060873f103e1ecc2628c6d00560efc1e58c55087e06321d1c06709a20c2c1d14469842200d4377809300021bc433d80bf836600ac88f4035806a1a3c5c587a30dde1bc40478001036604244c58469006a1a3c5c587a30dde1bc40478001036604244c5800302822e2c38f80bf0caa1c9238fc73b188501ce6708cbf0caa33ba01ac00300021bbc37884cb006a1a3c033830b0c4e315c04790830366037408480728d1f084433d808f1316000437786f103660424347821122b101ce37a80728cf7000c624800304f2313a01ac4cb00021bd437786f10cf6023c84181b3003a042401a830b01ba01ce07e80f303b900d6265867b13161ccc108871f0dde1bc40478001036604240398307006a11a2399c00300021bbc2ec80a08e3f000407380e9216a2a9201ac3c50972022c14f86ef0de2023c00081b30212262c02d80c10e7a20c438c8193006a1a3e6158153180500d637786f1011e00040d981090202016c110800f006a09e4604467b8422000c3ca4477a2ba415465f42118006000437786f10422314c8a5808f08ed084605d80010e8619ec5c582fd0422219233dc7430006000437786f10d1e19ec0498fed0916315c01581b28cf702ec3a18001105e084417d86ef0de2023c00081b30212262c38f84690dde1bc40478001036604244c580030282195433d471f8dde1bc40478001036604244c587328d1f1d0c37780010bb21ac405d86b9082618cc03787430006000402d86ef01421a3c2328093091600ac1df83cb206631546308c5d21b610fc26087070832226c3d9881f0e7e0304070906f17ad1a3e35880bb0d72104c319806f0e86000c0a080010d76431c443898b0422157417d868f01121c7c32a90e11a4e30dc383885c8e3f1bbc378808f000206cc080898b000602846218b1719760d6c3bf80e701c21c7a443c6b10d72104c3198003000231846248c5d0f4603fc383861f01220bec44c80dc84231bd437786f104211e8e001917e8e87000c0a0800101b61d0c5c58887208a409432a87a3098e3462443c0db01aa02ec5c588650dde1bc40678001036600a413386b90d62104c314487981121dfa432c0030282) (ReplayFast.packedGroup 6 0x64e0d780d901ae1a2406280d100061ae4358806f03ee07ec108847108d2064a238ccbf194209ec66742118006084410d807884231bcc16f80010dde2ea465f8ca1199a30b42cb835b042224ea234c0430543262431741af80060a7c0f58087000206bc5df8cb11992017c110837f077211ac6648ce10dde1bcc37882df17de0b040728945054225343b888310e7a03042e58fbd1a4d06be00186ef00de3ef42f08079043611ac0d7403580860dfc07e86ef1f7a0a7c0f58597006a20c43d08fd700c603f43778fbd053e07ac35886bb22a241d42394035810e1d4c3b88469006906be3778fbd000206bc5e3421b86fe000c14f81eb010e1bbc37986f105be11ec10d82c101ca251442289490b2e11c465a80c104421dda23dc0010dde1bc47e0847b172501e61bf80fd0dde3ef400086f30de21aec5d68ce900c6165c430807d05ba321c4a282c317ca010c05990a300f211747eb87931812336c672850f149917860008ba901fa08648648fca8b9f117425a45338e820302235c0431f9511a615e90cf214606d460f8103031d1166021806320f1086e37982df0dde1bc45f28bf10b2e2514108d0e300fb011c7e5406f8772000e00086b10de21aec00180cb01ae077c0378c5318b22e6c624808b00be0bd405d917f18c222943d282b7057612f46238bd7057a005c01e807d0016038c8ad8c450b7e1c1c0fb8fd7184a316c2ab835b0a66283a03ec0011736123c22e8c5480df000c06b80cb00021ae435886f100fa08445da80bb00de086c661406f842202ec89e83e700de000c655914319fe00045da807d0826077c06280d10caa1164234916708ae424c02f8001176a021c5f480e301821cf4418877100f60a8c02382c3191911a661986ef0412464c509835922f1116606281f7040a19d21dfc0471fe1086e15d802d077d0846108807d000244645df4211817601bc03e800301ae032c37a86b90d621bc410d821103f6116445287a50576076401683bf010e00043778ba717322f345cf8ba31726017c1ad84bd007a06e407188d521a611bc4684459800608440fd821b017601f406280d108b2115c84984590dea1bc40ec846906fe11ac32a88e108ef1cbc88a446b8de232ec63f8bf718860d6c0dc88ce88d333446508be1185a319c1ad81b90e022362108c6b1043602ec03e84130006035c06586b90de2082410882bb005a0a941dfc62b1f710a9600086ef174e2e645e68fc1178e0d6c2344211854a0dfc2358210854b33446508c2d06b611da10dc0bb00fa104c00180c501ae032c37881f7040a025c22b90cb0436005c02182bb013d086e06280d100f5027e37786f1013e0dfc10d8d1120a6237c2e78c7e84371bc42cb82a518f22fc432a81b911c1084637786f113ca277c32a82a4813f33445f08c671216333204bc0010dea2f347e08bc7173e414c5d487a503b2242c5c9407d810e000c0ef80d9217a2fb4863806f012e33fc65583e719fa450c1e2861f013e30cc082807d0caa330c63e88a5191a00f4007871910621cf43d880c12172038c64e407d8d6232ac06c8bed07ce33f430f8001176a1ae431986f50de201f453c85970312340c48f81fb0e5e075a04fccab01b22fb41f38cfd0c3e1ac435c86330dea1bbc09f81f722d631bc2cb807d0caa330c63e87a50372076448340978d62000c06c8bed0d7218cc06b80cb0de2025c6588d2b21c219dc06c8bed1a56438435886b90c661bd437781f7040a349c3838c2716960dfc0c48cc912461e940ec4097800603645f686b10d7218cc85e808701ae032c37a86f1012e0efc0fd867b04220a6c45287a5056e0aec0ec82bd0436178438e8caf185631946598c81078a04140dc803d01c6003c04f809a8e3b0d6c42d45e18bc2296c87985e18dde1bc44f18a110312234a108c6b10d7218cc37882110bc232bc6508cb906fe195452e467b8d621ae431986f50dde1bc465d8c431a460d6c69c861d13c6284482381890f4a076446943bf800603645f680c501ae034406586f1077e062c0c68073057519de61b835b13c628ac518837f0cde33244428a2c8bc30d6c33b837f18590846378821106fe318a22cc00117520dfc2f04097800603645f680d701961bc4102818b077e025c0c6c18d1999000e00180010cf62ed2001c6f10006024417d82bb003e1a3c22c45dd8bba28cc339866d14751a3e07f84c701b919ee00180910de20bec04bc097057517763778a11145611bc4fb44598de2000c04882fb0576007c22c848b81fe11e626480dc88b302ec378800301220bec15d818b012f03dc04b418b8d621ae431980010dde2e9c5e68bbd1f82217c5e3409f98521cda04bc01f00e7005c03b400b98ee027a001c6b90d621bc4005800322fe07ac0f48c9319fe32ac66183e71866261c32a863319fa01f430f818b14f1000e0398c5303de02840018c2480e707ac0f48c931866000e4c38002801701cc85280010dde002c05d917f08f2122c04b8bb519fe32ac1f38c3301ee19542ee835919e20ecc22c85d90ceb00045da841300d21bbc8c9845700f6011402190c9222a242222cc4d308b11776082822100be104c3778a132326134c2ee852f028a1d24407876922ca098a04bc0730dde1bc41bf8097196230dc695805f044204141ad89e913ca1c1c3398d2704c6134c2ee876b0a5e1fb43a58144812f)) (q (ReplayFast.packedGroup 6 0x317a04fc6f500060ec40ec809f075a0bfc37883ab00ee036437780e50caa4244343831d08ee237c14e88ba8437458c0dc8bf0813f000c17f86f10756081c2cb80bb013d084e2cb8cb519ee09c464c42118dde0844109818912521c9c49242138de229ea108cb510ece19c45a241b38f521efa0c5c7670cde0842072cca1198209fc66740c180022e7c0a086f50dde07645c981b9121101de00080e480371bd437985ce8007006c001808f00021bbc378807703ea06cc00e8015206e2efc5da808b03ea420c0e281b520fa262c00086ef175a2e648838b93172e0bac02e81ef0076062c04d873510621cf406084bb1f7a2f1a0c5c001057a0b0489d8ba880ef0ee400dc01b00ce000c0c08141101a005c0149033018a01dc00d8b8b00022efc072cba9017619545e6409f85423332037c02b081d00f637888a28037000c00d86ef0de2023c0fa81b3002a007484181c501f6262c1d9807700022e645cb81551761006e001801b000200f45da401b8006006c01ec0f700c6023c37a86ef0de201dc8348015008a084a01ac05d00be30aa00dc1810282262c04780010dde1bc45d38bbf173e2e6402f82f5011607941ad80bb179a12f432a8ba9227622943d282fb05760af45d18b930052038c01e800b206611bc1008a170e0e2f1a001c003171600d462c917f0036315c03084b900de0ee46278c5300022e6c07a8b8b18960bc4852806700fa01dc62380150062010c02482bf054a2f5c62a8c2501ca123c0f7800a80df00d40018b8b017645fa01ac035000601bc04f8cd700022ed407a8b8b198633fc03386f50de601f403b8c8d05ba011402190c900920afc6088be9043633ea04fc001013e2ed201ac06f006a03d4001818b00ce1aa435e83b500fa01dc022835106f50a96033829f83ee052201ac29f06fe062c0378003171600d4001830f002e0a9201ac0010dde2f347de8034854b2e2c15280ef011a00045d680670dde1bcc378830b061e08945d182dd057e02bc4a282151faa3f02187c30b20bd0a960008bad0dde1bcc16f8fbd08f50a7e0c5800300ce2e2c0378001175203d46648cbf0dea1bcc03e807705ba011402190c9009230145f090e3198a086e25a81bb091e22d20c5c06f000602ec0c5829f013f019c10d809e853f00045df8c171799062e03780fb00062e2c0338001175241a40018b8b17c200045d48cc900de1bd435486bd0de60ecc660818b19060d3404f8045219201246028cc5096a06ec19c848f1189086e00b880c832707dc06e418b80ce42c204fc0fb213101be03783b880e7089412a406f80062e2c03380010d521ae435886f305fa01bc05d8073176a33fc66183e70caa027c67e86291a0e099c30c8017044a1174646860f19f617fc5b84073817601bc00182fd1716019c00086a90d721ac437986f100e62efc6648d2b06fe027c68c86291a52099c30c8017044a117464a860f1a1a17fc5394073817601bc00182fd00ce1bbc35c86b10d7601cc07b809f0c52099c00b802500f6122c230818a813f132407b86f50de6115c03d8043009212d42744097884a1562039cb8b00022f3460b8ba880df000c5c590a500ce00043778c9300de2ed467f8cc318de340c07b84bb0b2e02ec1f38bf90caa21f433a8cfd1a021eec418873d0182038c8348be880df01cc69380bb1a561c1c0018b8b199231d40008bbf0dea1bcc03783bf17de07641708c9503720b0c4614073800602ec04b80f705fa2e2c03386f50d721ac403781d9013e104c314807304cd01be07b90a080371354313400380de006c0018c49189e00045cd807d04de311a00dc003003601bc6558cd700022ed403e826f191906361838688817f018c05f418b8ba608142ac40bf808e01ea00dc6ef00de3ef400d407989a618ca01ac00117523f048298bc6803701bc001800100362efc6588ce100fa09bc64a401b800601bc0c980010dde006c03c818b174e32d403185970e0e220c05f8034831701e402f803508d600040c58fc1178e1c1c15281f70dde01a404880010dea1aa435e86f10d7605240a78029020e151c15c8b970a4e0b445798351024226fa01ac4bd006a024414f81eb010e1bcc37881af01a6031c06b818d00fa0b8c03982b8842319b45a5418d80023f045e3910701821d0440787eb19e614bc0a782a480f300d40008bcd00fa11a201ac09100021bc45d680f500fa00d400b8043127e0ae201ac0011f922eb200dc00300de064c000807908e2063400d8ba7194232d410d803520a50636001806f03261bcc06281f7042a0844152807d05ba433a00dc003032601bc03c8471097a006c0c6846b0549063603784bd003603bc046819300060c3c37786f100ca03740c683a306fe195401a8a60831b131c0c6401b80be000c037807903260a7c0f580870002084410d8be11752063407280f5098e006c060447180021bbc37986f1179a33448238d3500fa165c16e8c9f057e251203cc079197d11a665d826f193d0a8632a8d34835f024437986f120e60ada0c9c2a10de6000c0c98091060e1bc415b82bb044e0b8c03780ef005a007c00b86b90d621aec06c81f703f61a240d784690c5e3f5c2ab8fb488d300048828ba685431bcc001819301220c1c37882b70576089c171806f01de007c89841af803e005c00086b90d620a845d641938006064c65890f119c1) (ReplayFast.packedGroup 6 0x1c3c44544118be209143074407880e00642084a1381e602ca508c04f09460f2c2044a0b8ebe0cea4fbc6c10c2527a639e849493cb16c427e852693c70cb41c849df8f9e1fcc300869f0a2126fe27e852a9323092c1a8498987fe14aa4c3c3f912e313ec29443cd8d7e183c3068055079a10224b7c4fb0a4d25361ff8612929316d44a2c1a10b5124fe2f8802e92771f943e88512924b04b429549238be217bc017491f89fa169a485c3171a1124260978350920f048c0e048e1863a0ee246fc3290709236e11382b491ab1d4c46748d18bd2196a467c4f70b3d23161828389225122ee249873d0eb922d600a8250914b16cc2d648a3809e02c244fc34b00a2095a3dac1fb01fa11e23d3c05d0a6a1e9c3da8144913306f404d48878d961b1c12b439fa29a01dc1cf4885808602c2342c3010d26132c34248838ba2140c2d3487d8cd212d243dc0c9018e1a1a436c115065a06aa435c1fd029121961298255065e0d3a3fec3c90a9e1ff2275c32301b613aa431c2d301652186230807e90bf1a4c277485d8b2a174a312c6230c4a1b1242dc3b301f6428c0e6804b05ae0b4c058880f10b316dc36486fc90af16e437e485586b61c721eac3d507a61b12423c4ad03a202c2422c7c3081120d6263843090671dec3f285989063008c0a4482f80ca080c06e4827805204ca40fc2050291207600a8fc8832701940c9481b8d2a1bf240cc0db09d120561d480dc90270bfc103848a902319847d547ff840e1ffa407c135027a042c1a647938b0e13ec3c9480d8782105a14fc20300ca0a7a403c73d092120062ca8fd08fff0c347ea47fd89a610ba3fbc4c7085d1fd626384e88fdf03cc0e984ad01611fb6016840a8fd714d40a247e99ff209423efc71f0f011f7626380c08e931d2439047d5895a1bf23e4c0f3095602ca3e3c0fd04311f0e1e783cd0d890b6616c86fc8f7f1e343c047bb808a3f2204fc1bb013d1ee607e84e88f67011c7e4409f8206027a005c0850015027e178809e8f5f022450547ad811634023d5c4c319e500de17a80368f53018488547a7897642e23d2c06920591e8e2dd8fee8f4316e47f7479f80a23faa3cac6f11fed1a3e034868e8f2300047e0478b80a2445a0c7c087031d0a9e04482a6854702241514191810e06420cac0870329106603084188137021404d441780c2105a20ec0610839106e030841a84c7017c131414580ba051223ac08b08e90276042809c85530224154477d80ca42b23bdc82710311de641387fe8eef209c3ee4771904e1e423a6c8270e991dae41387f48ed320cc3e1476790661de23b0c7ab0f3d1d7e3d5878a8eaf1eac3be47558f561d823a8c7ab0ea11d4e3f787e88e931fbc3ef47478fde1f523a2c7ef0f911d0e3f787b88e831fbc3af473f9026201a39ec8130f8d1cee40987f68e3f20d438f4735906a2002399c8350ff91ca63d487ae8e4f1fb44084725901e1faa352c81d0d491c8640d86a48e3f2054352400f8e52003a38ec37f03d60bc41cf47198f5a431a380c067101913c604884f0816f023405b40b3811a02ca307c6c70c1d0d463658350890b024c242448981261222134c06704d1099e033826684d7019c13542bb81220aea159c09105650ad604882b4856f024415b42b981220ae21c6c6f10719149e36485268b531bbc2d445ab8dde16aa2d6c6ef0b59169e37785a6886301a4218414980ca05220a7c065029d01fe031807e8163023405840af811a02ba05ac08d01690536032814c829701940a5460d8d8e183230ac6c70c29184636386108c271b1c309452d8d9214b2294c6c90a51149636485248a571b24295407b80c601ea1a7c6cb069d0d4e3658352869b1b2c1a643938de20e4a1c7c6f1071d0e2e378838a835b023c0d641ab811e06aa0d8c08f036116be37785ae886701a4219443580d210d2217c069085d006e232801a807b024401e40a183d60282041c001010519ee3658fe08cef0f447ed455b808e156a33ac0491f8d09b6033826c8c4f00045e645e180022f1a2eec0011785173e0008bbe8b9700045de447b80022ee223bc001176111ce0008bac88e300045d4446b80022e9a234c001174511760008b9e886f00045cc43e780022e5a1d1c00117250ce60008b9a854b00045da42a180022f2a14fc30d2261096e0fb821b80ca419a109c2c904231e1c0c5c8130ef50506032829e81cb19a416e409f811207ac1bf809f031d03060348436813f027c15440bb8bb2176c28185ac813f21643ab40778fda1e9a00dc003210a000c1d882ff0dea1bc41d580d900ee1e9483881d9063a1a1c12d902b003608440a0401b80060bfc37883ab01b201dc838831d0d0e40ac12d86ef0316000c17f86f10756036403b9071063a1a1c12d80cb007a005c3d288a5040e080c1d680011f82006c81585dd04263124612835918a101de03b809f0182000c1d682ff0de20eac10186ef14260394021820720a2413c1d8807b017640ac5a2826108c2227a072c00117322ec41ac8ba6818301dc0a0800305fe1bc41d58203040e0eb41ca8a230b2e458c0ad8cf6813f01dc0a0800305fe1bc41d58207075a0ec437a86ef03b2027c06084771211030600186f10756081c10183951446165c65a8cf704360d6446a409f80023f040604077800601dc04f804320a241e204fc003075a027c6248c5104fe))) (q (q (ReplayFast.packedGroup 6 0x211e07788469117021c377808b18b23fb462b808918962e2c624838318c21ae4358888a977f1bbc37881b10056420406c8a8103fe000a06ac6f101a6034401086ef01aa2a045df4f85865a0e2a3f7c04b0fdd2f0e3788bc29f07198c3308f751f06032405a80b31de200642444f838cc619847ba8487090a3bc400c80b69eeb3b2c78080b29eb713142434f1b890e121427e83cb0a553c0600b80191df30ad406d84848b5706842d54ef7898a1212778c6fb1dc70684770c5a90d860e42765c0c701920ad401684849117187c319888a9cbf0b2472f84949d0b0e241dc4e5f8eae1f2a724c377068538860d08d349c3f089482f4bb182422ec270ac5870a492d2e31c8b4a9c270bf41354dcb844a09a26e4c6c10c5d3716196838c9b6703cc05a4d7789ae446a615c2211855340e028813a975313d46818565175129ce322863b14e535d67ba8f7b0caa3d6a6b6c3e514b5340e2b284f50a712c5e6818b171dc535360b78d4c9a9f193c31e8ab89a7f0e4416687949a7b35fc6b581511ab91946328864f1569221607688849a73089c12a4d3589fa16a2699c5f5005d34ae1e487f69a530e441d544f1845a13c2693c4cf0b4a1762692c10f208522fe69288af047e22fa692c23b047a2322341c6290dc2052a340c68101b61a0a691cd5b02be393a690c5670ad615c457d4d1d8b76077268cc6c90b25345e2db852a9a231ab4353855c9a1b13dc2884d098b2a1752683c2510c25340e0de81b71c2934062dc896e99ff183467ec6bf0a5533ee2c9859119f316dc27d852a99ef01a403386e10c5d33ce7d685bb0a5533c628f859299df1b842ae4ced8cbe3022674c7d70ebe0d0a672cdaf1b3209ec6ea4ce18882111c6e24ccd999a3e0c2268f84999b11246664cdf887e11142218f888877373421d8dc8999f333c6e5446788ce11c266dc01b0b9d335e3638cd18cca3eaa667cdc7087a3752666c44b1f21332e446870b11251c2638486ec998f17b43074cc58d7e1acc2ac4c7598ea3672661c6cb1f55330668b87648c631c3c454462d8c621acc3164cbf8b6e25ba65dc4431ee132e676581591df132d665a8ee10376387a65ac1bd036e384a659c4fb0b6e2622658ccaf1aa234ec0dc8d4e995f32bc69f81bb1ad932be0de81b71a7932b61308ebe99571e1419d4ca58cbe1832650c5e70c01327e18e83bc993b16cc5a34c998cce1bf23efc7df0675324e13782731b5d32365058a2a990f357c0b18d789903056c6a64c7f82a2359a63ecc7d02e205640b28e4c98fb31f472f815f1c9131f60a9816b1d4d31e61318967028931de33084e898eb09bc6d94c7386b63c02638c4a70df931be13d8d8498d735d413d8d7698cf0a041498ef098cb16d437e4c639d0a355c1408e7298bf0c741284c5d84f209cc78d4c5b8cce185262ac5ed0c5d314e7e4801720bd314635f86c3046d26c602189b0989f00640108027005a3e8c2944c459fbe10c2621c4d5086130f677b82791de930de06480c70d1130d6118905e9867165c0ca410583d204140a24c31875e0e2a617c505185b0f643624c2b85de098a614c5b308fe220a4d8c0ed00f523ee26883d90909212e39f87e68bf71e043af871f105a17ec376483f907e047409088fa907f232408f89b09073212c41c8121107d212e08f811d1095309e37886fc8fbb1f742314c25808a4102611c3e3183f17a4300469b8d361a745cf4c1987c219243004a4983f2292260bc6fb182307640eb804b016530262f6860c980b1244601c7450ff12ff6198812906a12fee33480ad05bd2fe61f683fd005d01be00a806e97ef013c05b4bf59e5e3d1432a8f4c97e309847a54bef8bd2180c505ca0b0ff52fb604680910cce092c1704beb823e2ec25f4c23d0c0d2f9619183bc8e431c843a3851097c3197c37e4bdf8c062f6639d878696a30234048831d16a12f5e193811d06792f56193833c812f1b8404b4bcd8cf21c9c8a64bbd87560ee25b8cbbd16e12f2e06780cb0126023c59685db0b552f1e2f48602978703340658093177f0eac0014bbd8e261c2c44b4bb98cd617a414e8658972f11bc2cc484d8aee406a420c093011e16c45cb483b9076047c08e884c907720ec0908840976b1b7c80c4bb189ea159c2894bad8dbe050c2b3811f0a6e2ea68078512974f17a414e846f0cb52e8e27b857702422e7e2898b9b867a2e663af87d6972f13f42d64b9389f23e9a418c0cb10612dc6448870f11592d4633182de969b1cfc3cd4b4b847a28aa398c73110592d1e36586fc968b170c2cd4b2d8126023c28185ac96371c242894b1783763882579c04f016508ce11982350d892b06362823507210b9e04482e722992a9630f841a950b0a4c13b8f4a94ff0bd40f990c294f703c416780b294f307fc1c481aa94cb07e406e4a618a3a164a52fc0fb03f60372147c2fb056909de13b8db304fa3cf213bc29104ee0a3c6ce4a5d8e221c2c56049458a06251252dc5e90c0929566fa81611bb911d62cb8474949b014409c4a4981220c1406e4a4780aa00ba522c31b0cd2029c16f4a438982186420c4a4183fa043c0a5489b899a226a16bc2d7147f03c40594a338b7602b40ee4a2d945a193c32389cc945b276432589ca86af3d1c1ab8ec09457179c3014a238fe6180a09ec109035504de09e8015026d285e27e852491370f44218488b9136) (ReplayFast.packedGroup 6 0xe261c48b7f95122e3459dc70f16cd2a26389870b16d1291630086e70a2d0e260558761098a121401580190276291453683890246177e497870f12250e2624283cb053611942ef8b5d15aa2dbc2f488d107ca201474687030dfe3a247478387031a0e241eb86f10b521be450f83270db61dec27a8b230dc230ba2efc70f17022b9446883e5100a3a343e885df0a2d29b64ee870f1389291614d84650e261c2c4e3891516be048c46888050f0a23ac510492d925a00ac77b499f9cb639a40dc8dfa925b17b4307860d049a0f2c7ef8484924b1a5c262818c91bf0f947fe48d58dc218a241ec3d1099a12123b0c5b5094b06844cf41a78022069c055c0110b66309c36380aa88ff06042ce41a78de20c7416e82df09b6129416c8a810d5e00ac1c8838b03fe06b2055c5b308fe1bc404986fd063a291435686af05ba0b7c2d4838b0156069c1d380dd003e095a167c4c51501008600c83cb00410ab62db84011249008629581090265004600882cf0b7602b40108be7189240c463081da80430ab40108d36859f304c7d782cf18260a6c23280311072303c3b0479d8f3a0e123b0c8d5107a23444058761125a1c345388b3f11be2452496ca6d12222cec46fc18911bd23563878715125a2d4c5448b7f031223544684c13859e304a7d7cfaf0e1a1c3c57c4faf96221c5457e42cf859e34de66f8d1596da1c34674c70b16d52db666f8b6d0e222dba66fc70f0e2a1c4c5c74ccd81b20522630ca4d02720b8c00b82fb05753126014802b0576036c5404be781ae03645f34c218032095a485ca4d2062076a270c4e101b90666282802e8043066426d8021150106662dd809309b6138c485819901b919762f586d70cb9304e609869705f613145f34c1d8e8e1fe2609c4d1060e2f9a607cbf30576036c5408c0187b20f2c30648d591aa20225f9c235044e183a5f3c2bb005a2a025eec6bf0d66154a5e9c3f718112d6e41190230f9e0cf4351851294f303f42774a7389a21a1a534c5070d89276e27b89db119d294e674851493b7404c288400b85f2002a48bc6a70df90b3e1568093063a136c540802100560b3c24d890b8de21bf435784e3102a0e32167c389228e06b2008c01116b62fcc48b890b015a16cc23f84810dde0a6c0498465180233346098217042a303c68a8be705c60aac11c8a790302067c5ee89db049a20e416786fd20020ed4353836517a618ac5278a5314a229cc3378d36859f02b417182390dfa40041da86a706ca2f4c31582cf0bd2196c402876b14d230563878713151529a65368c4914d1304e5f980ad0b6628cc5ee81d8981f242c0184c0197e60c145f381ff042a07625f9c01f01a60aea5eec19f03362f9c15582fb17ba276a5f3c2bb01ba089c4744bdd80a20b8a485c90b14f316cc53c490b812611fc5ad80ad0336242c15d88fd85f623f2167ca7702420b3a5e9c8df203a44fa485c01f044e242c1714b5b8b66068453ccfaf0b51197602c85eb0ce619724e1c77b100a196a008c0111385276e15d80d3005d270e2d9899f8b521ab437786fc91d70dac5ea484f88060934309483990721c343858b88907345045c642cf983a303c3838c2080b31dec402403f83ea0372018c8eb0e1a1c444ee401180220b3c2d986ef0062213c0c0829b08ca00fc02c8839107a17a432d880b0ec2237c48cca710e1629ba41ecb5f0e1a2d6a41ccb690e162d9a01fc99f1382270c2f4865b10161d841c2832b132900c600885b30dde1bf47da86c7055e0e240d48011059e11fc240829b0126119424682bd1996337c01780df01fe03f407c84e109c600c41718ccd0472014441c883d007e28b2474c31b05c5214e674851680230044167885280b323a402c48fd860e1a5a02cc31d00b1214e049847f10a629e42d986ef11f9245e1168303057523f647488530dfa1b1c02c82fb0576007c68a81f506f60eda475c9db0e162762474c017002a0aec06b81aa90a7031c06282bb005206aa427c6c70df9019e2b985750ac22a7a02cc2e3044e095a008c2cf0b6611fc24086ef0536024c232848d057a06a41c482af0dfa1b1c0088cdf005e037c01880ff01fa03e427084e305c6333411c8051107228b441e803f00b2213c0de8066909f31a41498b9c80b32e441498be2807f048c01f80590bd2196c402876b0c0a0f8c475864f11d920f65ca8293180d20e663d8d051a622fcc6758bc91a6e079c175805b0986002a033c8ff0c9e23f202cc6c70ca2246201fc6c7122e23a4324892680231234008813b0932213c630806900ce018c02c883d107230746078c13180230545ca81f3007e0bd425f80e1001520f6033806517ce2f3c5e98bdd02460d6c41e484f90a61c2c4274c618e2621d2167c47f059e029c0498c609f6b2bec3858afc98c329e46304f918e162452710c9c51a4f1c2c4e34cdf855a069c06e4a79860a29e40ff801d01b93336183868698c331841dc4c678aea15844dc4c6183ea0862542c06b15092ea63698ba8987b319c61e4a7f80be29fa3d3c1f10f4d317613e8c5c98a70bf46294c3399be33320f6c1ed18652a962608aa4975b13d45d6489983f6176a01dc03b11311ebe17887ae8f5b12e43d647ab83e61eaa3d4c2f30f5116ae2da85aa98b316c4710422f845e09a262bc2011a4d312e0fb814a989318d451549458b6a2512435c10f10d5)) (q (ReplayFast.packedGroup 6 0x2ac2628011090d0e7602a840c834f0f944ef4011834e00445fd413b82760e743858b3a873b0e7409dc76111f21d84466813b141622fc38784df12522ab441f8fb4917f1d84466813b141622fc49448eb9286050c4b6413b941602ac466813b11d623e6363849b184d23ae389870b02762d7c4bf8241134a0f8c536413b8e16048c0da848709120324016802b0032341c05a8259027623ac74480990476378a466c1b50156069c7ad48bf89be2e04561883f84820f8c4d247619eb602ae05586630cc21d8441f88f9117e02ac41f8465119a243c1208959136a1c3c04c8ee113fa1e1c19389aa936b026450283271dc21e1c4d5c11d0681256633089f4921f198c4f448cd8cbe26d245fc83f117d231e07b8c52917b0a6c468483f8156198433184650ec220fc48786610df620dc45e88c7119a28da463c65f16f61c3c5ac48bd8cc6256241fc83f117a231c4d5824107ca35b43fc87fb0e8e1d7c0908c6093af2e6c28b49ab815626ac385865f1f6926ae055865f170202ac32f88f18e262d7a463c0ab0cc619843b088f1107e22f40558661118e1c2c44449a789ea1c7a463c1230cc2197c3318adb0482231c57249a582463a3452d48c78bd2291245ec0ab0cc619843b088c71179232660987f8918f02ac463870b0cc624a2463c0ab107e198c330865f11d6264a41fc0ab0cc619843b088c708ca02ac3318f830cbe19843b089ab107e2b8c33089a4907f269c464809904a604dc41f8de31bf20a3414382751a7637a46f2832118a526ae055866313551d8637d87611de124fe30a860f080624fa055c0ab12591296193833a86c31b043ca40ab86c216cc05586c7184d02ae1b085b3015612942efc9cf0bbd02ae5bf80ab06c2282c4eb8fb5125209040918af70e1e287c19383410f0e1cec52d83e309be2ab257bca3d064e0d043c3873b14b60f8c26f8ac295bb2e6c5d849d78e161c4c5af897f0482048c72487870e76275c536c4df155d28763eb875102fd28660a187d70ea205e2505c80b14d9275e3248c22931b0b0c4684907892a300c30248cd87ca026448348bb892a300c60f4703809a02da1b0c92d0e0622ec1b0890f0156349c055870311760d844638465117a23c4466824107ca30146b648bd91861c3c45e497b941635b245dc5b51dc50d860558d2701560d8441b812308ca28dc4ac809912f61c3c5ac824107ca12543e28a1d0f0a22ea4bdc12316f60f944eb4959931a1c3c4bd43d787ae30b21b0c0ab1a4e0d82494c9930e1e25f22d1c239198d0d8657b81230e0620f405584651d1e0d844ac870f1252168c1c78391072a0c9435b86c115ba02646078a190db60d9c19e87870f021cfc3c68b0d06be2d5c12e862e95bb1c3c56a492981562bdc4ac836108ca3a3c09189290132303c7da4929907a119456c85e90482309c35386ab13f20c9c1a087870e7e2c3432b892915b93b8639e849292b30d8423280ab15ee3a3c5728099181e2e021b0c46501561c0c57b812312b20d842d18391064a3b843878977127a0d9c19e87870e7608fc6b64ee19306250c1f28367067a201c3c3436181561c0c57b84651d1e25640918ef913020f9461389411dc21abc19386db03020e2c1ca8367067a1e043c4878d0e821d1c1b081bf02ba145a77cc0ab1325241e09184950f8a1f2c3e887550a2a241c27981810b5125664ae870f12b13a3e09187130e1623ac744809916be303e12083e5181d3a2656d85e9048229167e087870e76192c30148eb8e16048c4c1895d0bd20f944a188eb0f0e1e2439d87471489397e2ba8b1c95ef02ac57b8d279dee341e01680191a0d2c362f586730cad2bde40580ab08ca27344d4893515c70f9404c84950f8a1dac11e8d6c95a7026424a49298cd618a2405c7131a4d1d867478f011eea3be2381c70310161d8447cc9010e1e23e2405c70301563a3c744892910162c343878af690170a6c23289b511a2202c3ab89e904820b2404c89f595921c3c56249e992ca1c3c4af49b5960a1c3c57a49298e0622fe4da870f135d1c0e0558e8f1d120a6c23287030ec222fc487c9290e1e243a45fc761119a2344402876b11e222fc6b648f191ee1c3c47848cd923a1c3c48648c7919a1c3c46349cf8e263e42381c0ab1d1e3a247808f751d960a6c23281b50276273c09189f50e0628dc1f289d70e1e25ec12080991cbd275e4c689d7013227a43c34a3795a61c3c57149d7931a275c51b49f582460a6c232870311a2201440487850e8a27d41f2849093eb3f0438789f513ae25627e0c95d13f6275e12088bb864e0d02444cad50e1e2b92381c09308ca275c45d870f111225dc04c8df70e061bfc6f68dfb074e0ea426880dc91772d7c4c180991bee178c45d81c29f6b2e043878b5c93af2b443878ada939f273c41bc83713ad273e23289cf11a220243a289a507ca125404c89ab926e1c3c49949a593561c3c4d249cf939e1c3c4e04ef9834204e40ed48fd91fa0ad2747c02900563be2744cf011d1200b4683c3d90796341a744c48517e63f7a157c04d016102ae0558761055e3a223dfc35f0f7e2f52746c7f90ff61d7c3a38c6198c20d02744c31d1cd30b7416f8e5b809a30ba630c6a30a2930be07980b098271d1c28b4c0f9ada300c24a42af855e24b67da89258e1e1c4c58943898e2626ba157c38901560abc496831d1249) (q (ReplayFast.packedGroup 6 0x2f6452d44e189c2166a817cc1d14b53c06212862c833b2cfc56b819d15f933de0148f008ee7024c3b9477b864e1b7c3bd4be98c9a01d42278be899d30cd457b47498e92401260fc23f126d305e11c8350981f15dc0ce4c0187ba1812598c5e90cb12b063788ac115ed032e2da81a1129216b40658a9293b70b2445ec7570ff522a62f586dd0cda1f4e13086208a6f050c36f84f90b822744270cc010a6d136626c84e08e87212c32b444f8ff21d0c227419d88de0f9468689db0fa6060439f88bd0721034e27c85c1181e274202cc6f119d2307c454805916fe0cb460b8fc11faa2cc40c0819d1a2a332c069902d125a40bc3858ad519ee2ab2817cad719ee2aba816cb3f0e162dea598cb311a6d40ae2ab902f0ab13e4600b80291f212e7e19384f7173d40960258138915322a402c501d864e0da45d15011861630d2765c60d00aa0942647c4f50e4122a6674892d1d961c54389870f183e22245c78b7b1152034c6474ecb983e305e19681a10f2a19ec1c88dc50d8e02ea2d5c0c90bb502ee2da81a10de20ea41d78c27182e032476580bb0b553fbe2c08a969eeb03642744b318cbe3fba069c32d1f823f547ba865f01a63294598860ea01b133c2434b31833a2cc267bc46f07be40344ed87e70af2019c39f89ab0bda1b1c3708cf70d8a14142048fb10c213f56095824f06a13e4609c8b4499570c9c11d876095bb2d14467c04f03b522b627c85c12009224e1fe8610900f048456e47e9844a18ba02cc0591a6e16d47c8470d899e121202cc05914150f362f68ff680b301641b0cb7b0e161c4c59f4059983e0f343f4805881a7197c7f7836106660cd45fc405999d224b45bf888909ee11bc02c870f19be22a4456865f147a0c9c38683dd07fa0fb40698ee30722060446788070fcd1c3632f8ced20221b745c3405996fe22242378ce9125a13dc448888d16de1c345b5865f143e0c9c36d80592022331c1fe83ed0472034c77183910302404c1b38cab0fc91fa6389870b19d2307c1e6892d16fe2db4449889712fe2b5c27b865f08de288419386d506d640441ee83fd07da3f543f48ee301a615942f285eb07162c943078b652092168e37085a2a0230d8430681810bca40447d350198bda18427fbc42511a93fae32f8cc69a0f197c30a45a3884a18ba1e6ca0b183e3fdc1e6871316f6168c647c4f70e1e1c4c5bf8ac30ae60f7c64790190a21168e3898888879b3fdc60f8ce90b46287c7e88b3d16ce0c9c1e647e98e3e1dec3c087c1100a0cec24a82c30cb50f3656a846f155a0f7c5b786db0e1a2dac32f87e900ce01646768cc70dc201541e68d0704a101665b1805913551fa632f846f0a22276c3e981810e7e26ac6768cc700aa1fa22d1c70b0b462cfa7eacd0d13b61f4c3eb81810e7a1d7c7ea8495067a0cec04a811b0472076c37d860e8b4713dc3858b7f14422abc7f58b6d064e1b541b585791a1a197c3e687d70e3e1d7c2f5833b0b462d92248c4f708de15cc1ef85110922406639e87d2a0272b547e88b3d1f4e2d9a5a2c1d703b603bc05948cf968a233c572846f1719403627b8fa69fef33a44964fef9faa1e543074b4589ee2d127f5cad707be2aba7bac5f10bde3dd27f0cfed0aa53f7e2bb857b15592a6657e857f15313f6e2c18afc9faf287c2b989f29fab1b042f88af69fa32cf427b8afa9847145457d4bf393fa15e44f740cb8196308a549c4cf0bb515b606180cf09dd034e5f980d28ac73b8c1c5401f803e08dc15880dc80cf158c03385831a422bb22b1c56d1fa2158a069c0d31ee915b65738afb0ada2a4a7e8c5650af22a727e3c42f0c593f06047802515ed158e556856316453a1e7668db902a63a1a518c6cf0daa1b4451840d381a60ad27c8c6c70cbe309a1c7c38d071e02447714f83811e02441c74f759dc600bc780c19d15ed3be62b8858515393bc606485d49dc70ccc19a802e9dc3023c04681da9d1f036c0648322999b3fb42438ccd0ab93a3616784b480b317ac02c4a078da61b545034e898d8e2f82724c3ff1a4f0f2c2424d078d8e1bc419985f10d8933a62dc86c70de21bf432f8b6d0d8e1bc42dc86fd0cbe1c343878ce8991f2b94237849098c3085c1dc4c5984760cea1b0c60d06c21852629c62f0c5630b626a842e9847035c103900c97a719945e94c1f8d8e199409d4c139fba0942607c7e50eee4012601c3cb091130063bb87e4837f08340df48cd8cc6309a010c4c518021212008c01100422b8c7ad4021802213f42d885a9119a31640108ef697370bf434b4b7b967a1c3c5aa4b57805600640994b3b8b92170c59148cd95c60042319caf70d6e18cc46684f106120e3a57bc391071a0c1415a4ae38d9219842db8c2693bf1e143b5834113be1812522cfa90dd928de11d897e93eb1b8436249df87ba046c29549b597be0d0a4d5cb6f161a2d8a3bcc8050ef218824d2c5b109fa263602a80510a5525b632f8d0692b30ad4487c3a907150046008892c91f313d458c40ab8e7a1cfc6b6898d0929004600880ab0cc23d6a466d05f0c651d861b3833a82771bc47d54011827602ac3b086c70022341c2448c270b76177a3b0c13b0156004437885df14163d6c2dd86fd098a3edc26f8a81005a006412c876112523ed41208c8f07c622fe561883f8e1e2ab23b0c70b0e262d7c557897f04820f8c6474011863a) (ReplayFast.packedGroup 6 0x3fbc57d4be997fa0d44197802e96db2da4599cad708de2cfa55bc28504de364a54cc12f06a529166de8f6704f23d2a506c19703a9281e5068a071531280e7eb8a02941b2b0c589857316dd281e2bc8575155d0a4679a8c5d1b5509de13b8295052209fc6c849d38216043436245fb8d9e17ea4a4c9491e6a0a046d549ab8b7621f24cdd03103a9265e6a78ab70c822afa4bdc26116c5253e05181d8929309ec1498d92902b0e9c40a4945961e159c59948918afa16144a7472180461c82446c6e10c55212e46d8f84903f0dc44ce472d8dbe13e423785c90e5a1d223f3c559103e154a322c6370c8a274a3a4c5c90e911f7e41186ec8e9313e4801459d87ca1672390c01302723b8237fd02f1a19195e11e8c228c070d941a645fb8db21b6c506459d87c62a3a2cdc241017511fe27b84f915d908d62dc8526814b15c458e405990963e9a00fc01f00b202945ae870b16bd032e1ba8371132d02ae3518c58814b1c4c00f80591f69007e5bf80a5015616e42f48235003e0c9436187210e1634544bf8a2115c609041b58ad701760f741f08525155e161c06586028177166c19d40a5815616e42f48235003e0cb419286c312fa224444689c5143e09044ef87c50fca20145b78d150db62b8c2fd8ad501762cf427c846f1646195c4d5866b0dfe11fc2ce852b03020f7405281da817708d400f832d138a1b0c05585b912fa0c942f4824113be201444688910342252406585ad0ba2119405d8657135619ac23f40ab8e4202ac11a801f0d5e0c94385892d16da25fc510813b04820dac4bd8ad68e43007c1968a0a846b08d45bf44a3a01a333224ad009077908d6389823488ff0cd419986c10d6e04b4017842b0c5108d611a80ab003e0cb43f342358bd2007c19286c3019611fc4a0896b12e61b7c11a447f803e0c9419685e901561b0c065847f0b7209044ef87e50e1e2dec66f8b371f422b8c237888888ff266c4dc86df137a08d62e084f90e9102ee2dc852b03b6128c78d401f96fe007c2dc80bb046a17a423f870b092a13ec68a897f06ee2b8c1208ad714420c9c19d87870e76296c60c83dd1c2a2aba24ac47f0e1608d44bf80bb048211fc2f48235003e1254301ca070e162c948168a2109f21f7a23fc5e9003e12542dc80bb046a25f459e82410c0613ec5b78d1515c62b54237847f06e61a9223fc7e5100a196c32b829b0dfe11fc1c84603817608d44be8241003e125459e85e9164613e450f86df0bf70c9c39044f38dc21b14270c5f31a65007e5bf80ab003e06762be892c803f02ac05d8337046a016400f870b1a2a06744bf813b0482094c64b84df0b25007e2f480ab017608d400f80cb140e13cc385892d0bf6288205dc4e10e1602ea24ac01f092902ee11a8b690176138411a8603138e157c2dc8235025e25bc2b88b248c0717a405d84e1046a271c11a812f069e0d441b2823914421b543258a450c0502ee270823515fa271c68a86cb027602ec2be819c8ec30fbc29544e1846a01645b380ab138a04bc2dc835104721e540c081a1167a2dbc68a8ae3143e2b544e88b3b09c225143b049d189f625bc2958587134f015420584f1805a0952270c6db16462cec27042358e2608d405584f10fcf1c3c27d85b90d9228f44ee8b8d13260c9c1b485e904820cec3c38cdf0e7604ec3028ae507ba0f84292858715851a963b5878506860cec08d86a1180214aa278c70f0fce08d467b84f103021a940c08b3713a21f944d380d31469269e27c85e90ef628f2352c99b01a626e2278c5950f2a0e341c885d3166e27745c68993147a0ea427885c109f217a412083270dbe052c78886a51d6e1d7c1ac833a928b157c1ee852c8fcf1f9c5bd801f9f8206843ca8af7072213c400f47e78e1e02ac5aa849589fa032a11ac2350e261c3c24a476194b611bc3f887e10b3918ce2c3896e892b04bc1a88795034206042dc899316aa28f40698b3709f625bc295855f0b0e0f745f48ac2846b1c4c055c0591f6a24b4055823516de2d9c4be89c50bd2090424a86c30d5e1b041998a1f1a2a04ec3b08ad51fa235b40d085b50b5a1fc4232883d0e6a26ac32b866b0c65125611a897d015627141208b670bd22dbc4968d15092a3f4450f8761864e1b6c390c7610d4912564be824116ce17a44488b6f03421c841c8879515ee2b5450f84f1003e35b419386db1646269c3f842358fce24a2052c0950929007e0d08391046a00b41c683a90b6a251428185d10b5a007c05284848fcf24b405587e7064a1abc5058b7f0e1e337c1208a3d027622246b687fb0ec31d7c3b047e78e1e28f43f38b7b0156282c80e892c8fcf337c05581a10b6a2bdc7c8872183420e4457b823509e20e341d487951f82029409d801f0d5a30a406540ab925a1b2c5bf89290bd21f9c68a813b15aa0f9405d902d08de1c840c080ab202502ee19686cb034237141c88795017619ea3f3c32d16fe1b2c496870f19be1f9c5aa813b181e2b9281bc5050be627d2611c3e5119235b23f3c32d0d961bc40d085b51b8a0e443ca867b075e02ec0ec84af198502ae3f287e70ed602aa390c32d1fa22d9c1c8879505360d4432d811b100a1f4461145fb864e0dac38f87210bf6208419d85ff0dd91f7e193836b0fbd04ee330813aa0672e6428a44e189f2050c270419d833a2da260fc241183d2f6660e8d6c8b37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa960249040848b03147ba41cb986e1a5a06ac65f0c1d02860e5865f0d161b1c16785b9184e1bf437780d5057a0c740e9908905be0934122800317160aec1c18c49208211947f68be7098a42f41728627206211cc15280830bb21304445910701420c4a06ac6c70cbe16e437e86ef0d76035410b821500fe0e8c30184730506000c7ad84c507fe2a04295812f12d90a0e8388283058211c2301c3190762278400140d58d8e1bf435c8c2701aa1e2c30942cf8396197c36382cf0c06309c37e86ef0ee6092c18e908905be000c5f38c4912151dce3c582150b261dcc03e85dd08e60e8c44882c108e2206611382b88ee71bbc35886bb0ab60c8418c83b1000617747f6877300ce133c2a9478b83b207747b391250f160eda301c2cf0396197c2dd8603042e22d44c4831d048a0b7c40c82ba9313180c10b85bb0cbe31643018593059e01f40e782150766281c508834f06622622508ca070cba164c4c4499b86e627124c4c149130b05ac74344918e161242114c6c104523b2a45ac603042e16ec32f8fa7003d207e196834e8dd70ebc6e2837a82d7348c0b581551ad1180e16781cb0cbe180c375831d048a3f5c16f46eb940e072c30186eb059e093c820881f076e0ef418c85bb06423dd41d548a18e1e0db450f481f8b260d2c0ea886b03cd1e9606388188e3307fc81846eb859e197452682cf0cba180c2da81cb03aa40c406281fd017e164c0f3465d805222d2301c2cf003e092c1bd8c9e88db015430642cf8396197c36381d3059e309c37e86b90c26035410b859300fe17741d1846911220b14161847308e20c6415b40d581aa07640ee808f1ece0424892805300060f2c01742cf8cbe11b40e782cf06a2119e360860e859f16ec2da81cb059e119a248c377103d119e32f81d306f63d6c32f8cc708cd11b60e5865f03a6007c248860288cf119c2368713138e28dc5b683751e41119e387870b16ce29bc4be89c51fa22b545b18b3d053a0ca4233446d962611b45b744918cbe331c61b85bb0b6a183c30a8c590bde3fec18c840909221a22301c5bb0b6a197c30786150d2e17bc7fd80ff09d21024248c0d900a6266a167c65f0396074c00f41e7892239946ad81591c9d074e18e82e28397072c0e9865f0d8e16e409786fd0d761af42958fd506a20ffc32e41d38dd6072c4d8865f0d8e074c026824b03ce085c10a81cd03a2164c05986fd0bba3eb435886bd0dde019c1a7902b075e0504001802b059d079e125804d0cbe1b1c0f386fd08ba164c2ee860302ea11da301c6c70cbe1bf41a5816907cd079e2dd80b3018e03140788bbc83a71bac0e581e703a2074a0f3c65f0d8e1bf47c886bd0c05074e32f8cc7039626c434585b50b76074c1a886c30d6e1b04198822f0c26164c0278a1108121f241e482bd063a1f9c03385d3029a124474a8e910972079a375c1cb0cbe1b1c1968c2702763f540e983510cbb092c5094491892235a40b28eaa892305440a98d7c8397197c36381cb184e07441bd8c9f003d11b65c68ac315ca12445aa446788de19720f3ce791cca3a0c74a8e9900be0ba40f380eb01160c4a0e5c6c70cbe1bac2dc86fd0dde1ae40e5894d1eb6000c4d8846908ce0ebc1d8909a88cf1b1c32f85b90dfa1ae4309804f129a3004363865f0b721bf44d885cf0116000c35c861307e625342348cc70d160eb423990eb08ce0af405182dd1fbe206414d826d1ece44b42358fef130a00d43d282e90e320c4a0e5c6c70cbe1bac2dc86fd0d7626c40e58365114211b44c483b1039a14ac1ff8c589313013464f83bd04a208948378cda91431b1c32f85b90dfa1bbc35d83b7000607344c48f5a83971b1c32f86eb0b721bf44d8847717e60eb41d784730396075c7f78a6b1141072e02686bb0b72197c0e58f670a5609441ff80a318b13fbe22e86ef0d621aec2dc833903ae07842908a6b0b221c5c6768f1b1aee13542ae4bf38d8e197c2dc86fd20de000a375c65f17e60d947f786eb0b76074464f83bd01e22bcc30a50038d8e1bf435c860e9fdf2fcc1b2804d0dd616ec0e88c01993e28fc1de46eb8d8e197c37e8bf31362164c2ee8c010dd60a825f9c65f17e63e442dd8d07009e10242f7860e9fbf0c7416e8fd787723f0618282ba940f281c3858c009f23197c66389b10d8e1bf435c847708d2184c5088003075a0ebc2398f9103ae29ac7e04467a0c6119a7e0c6b10d7646242ee8067207615627c8ca11000641dc7b38ffb015a0ae423342a38caa0a8a5f9c9b10cbe3e442dd8bf301463e9e18e8c589f23197c36386fd06f611da7b3c02d00521bbc818907701b231b6636800297e7013450949ed97e615fc4f64ef1818a3bc279dca930b593c6e186868889a7134c2184197832e075c0fb81188a8315044c94f11840a0462578c70d0b5923e623f88f915e127b64f689ef0aea27ca77ccfb11a2a04941a74c5d87923452148c2911b0e31747864db18b063be26d5c23b227d15065c6829d151514ee29d85411fb9366e30786c10699353e30786c10bde17c41a88d33824a00ba68ac32f066200ba60cc3f318311f2602787c8956f0364218489191223002148cab7052133de26484e899bf36b429a8d64999b333479d82931b35333613d82811b61325e185826698b313a4265869698533d8c7bf837f1dd130660978be8981f171458c4c019fbe) (ReplayFast.packedGroup 6 0x9e473d4b1782a23b2254ac1511d85270608a81aa84232a5413d8d5482cf31d40b3821113810e8e0b68cae82cf31d4143828d04ea36420aacc7d0746059c6a881551abd020607b808088cf004c012899508ce25b2583c4fb13e92c0609785b91dc12bfe27a85650a252bd63328af490cf024c0468091011e026471c8e0f08de06244334afb962e395a57ac5b707fe393a3a1c46f0e86166254ac281052639ca516c6691f55125e35b86c10c510b1e04c849684230a04149828d1e1506166d58211058d060e0c1818520f5278e0dd8e1a88cf094423349cb996a394a4bbc9771396350415f8d4693970b041618d8493931adc6e449c198de36024d1cd8f0caa367a4cac091011e278a4bbcd451b060b146d0493f8cca24fa499c6650c1924ae2db83ff19fa038a452c02b0a12229464085a691ff3a1416f48cb85c203c405848bd859622f43024877877e0ef20c9c4d50325191638989948c7719144e4863b13951e3e11f8b028f07270411e89328d5708fc11d897682df1e0c3c7406580ca05a463d806502de15f42c186ab10ee20ee36386c90d962bd411f89ae8d5701940b68bc882df05b40b4816f02361aac41d88ff0df2232c0ee48ff8d921b2c4d986c7160608fc43b837b175d21de03e8c9a8d5721dc35548cb88b22e7243bc6cb0afa048408f88ca90eb03cc25588a290e7244c0918afa90771b2c2bb812113891aae36486cb1366047447f464f924218d4495406580ca193c364907715d9193e36386cb0c9e04844dc464f8c96397a032c55f0c9e1b1c365883b0c72192c326887310ea01940908a2c80cb1a9c35584250c521ab42a984d70ab2081433f84e500c921d6365812113a921ce3658121134521c633f86969077157c32786c70d9620ec09089cc9077157c2be864e80cb019408d86f90d921b2c06e8ee11075193e36386ab0d4e1b24356887510e62c0c43886410ca6193c57f8a9520f241f458048758d561a9c36486ad0c72192c3268647160e21d443b8a97161e109483ec5590c52154c10284d70cfe139406e50798d8e1b2454a842515fd41de36386c90c962ba283ac329070b0a741c247d38dba1f4a7fdcffb1c261a5a42bc6c910ad41ce11f8367064e2fba3f6c0170fd941c602580b6a0d70c2461a5069865e0d32833c6670496331a79ec6670c1d3c7e2db83ff0a49242e100890a98eb3c7c63a8d8a9e3f3cf413c82731e3d3cf678982851e79418636486ef0b621bf282ec6fb05bd35e60218d78a0b30e641958380a0af13e45cb4edf8cca185270ac5b90a55383627d8e14837b02441838e94836f06f40db8e0c9ccb0c1c15d4e5d898e10d270ec3e10c01384670881bb036e3872708ce11037a3b7a729ce531be12df65be8de49cb3006403d4e579bea39640dc8e649ca7398c0dc8e5696fb394c0dc8e5c96e72dcc5be409f8442027a82ac23b047a27325b9c6410c96193c5b94b7da0aa2df431e8b74a0ab18e43238b84a0a719345be4e3784f238da828c34b077935a6186868682eb0d2c3cf415da0a205d40ae815b1b7105d68288d6702ea35a2828c17302e205647664eb5a0a205cc75a50519b1205746b050478cba04ca822c027081540fe4e98132a07708cc1594e5182b23942817c59503593b1e76382931db50f3e1e7840aa057035c1914d2b88a234aa80ec4c51a4d392e00a901c990308040d5416782ce3202691ce4b1a46355a640c20b18fa32041d1425980aa00bc1f98258a04f182412c45c791d602644fd8143159d0a9e0a189048077087c16182a70b8e00ea80ec02b081523be0a8815b1bd5218607c886091cb23bc47385c311c93eee1028fba845b08b4181905e8273011409c43d1829e0534062801500f5030626683d101813f467e885ad0b5218441e5870ca02b198c16e5013820e05327fdc30b04d53fbe101814e9fc3048c5ea425980aa09627ebc5f3085618ba7e8c6bf0b5216b41ec870c943b287428b4fc78d861adc2ab4fad825e27924b1c9630aee25f24afc5830afa257a7d3c5070ab132763778c9c9f233f647f04231846209a23f5c1f10fd5392e0b281591c9534d62d88d349d6b056475a4f6d86b63db27bac3f9194918c67ba863119953dd63898cca9ecf054c0a88d7e9eb3198c18e86969e2f197c4d5c3f91811253605689aa909f19a442740e38cca253201dc0e3007510463338410942f16c450b4c4b820e312a77cc6f11ecd3b2e18d831501b93a660298ffb0269102602984089d2b03f48984e8789ee047c2899015204d3a0e17182e1062a0aea474c0a311d139e606b80d90d0d393e0468093096938fe04780930b59333e6198cce9c77134c2ab48d5885a19f446a4e2d8d6a1adc08c4d7981da02ca6b2c5ef07e61832691c16502a2359266dc3b10005280e26284e893db27b45014c19880a306263fc4fd0a0240c2607c1f52061300659d8c0f16792fce0fc81d497cf0364243800296db17c406a4ac58a0a0f6a534cf2b1baa09cc7aa431785c20b8c18b82ba946f093c77c4a118b062b12163c29d058d27860288250874731f46bc8c7f1ab10a0e2398283074526861f984ff0a5526263708a6892db023c04883909217081c1c648b5916a3d6471f82c31e3922d645a82bf058a38ea45ace2d05823c5a445c4c90bb51e2e17d82b68ee722347e346038dfa26840ec438385f60aca167c29d0701)) (q (ReplayFast.packedGroup 6 0x342658dfa844300346fd84cb04ea00346fd8de900ee008c00e8c3701b9041603b8d8d00520414241839f1c1e379a082c05f1bba00740118275072501de6c6800d1bf60bdc6f2805f1bba07a41078df1020209d418683071bda379c1ad837f00ee120c0ca84bf0b2a448c6fb400d85ee379433c800d01b6083c6f882f71bca187c02f8ddd03d2040413a82fb05fe379c6f682211b0a0dfc1ad81050a5e1ea46fb8765211a34240ca400d841e37c417b8de50c3e017c6ee800d1b1a13646b18de8801b0bdc6f2867900be377417b8de51ac6003210ec35b1abd00361078df10982017c6ee81e905ca021c02e82650f6e453483682f71bca187c1318d43001a08746f484191bc610e403a855b1a7513661078df100be3774080801d004609d406f80dd099213146fb87a71be50bde17b84bd805209a2245c5071de10e7e02f8ddd010e07a4172805d073d120e02f8ddd010e07a4172805d0e390e4e25b82e985d2037217bc05f041e06041c9830b05ed0e4e71684970c521afc08c42a980be377400e802304ea204c07f8ded18820d6c6f2420f898e005410782a9208234ea154c20f00be377413a8bd1179e05646f080fd09de13a44088218841f017c22a845714a907b64b38c2a83230bf417b40778eb201dc42a40bd84f2231a02fc05f017a37a417e8de519fa360469d40bd817a043e69d82931bf102f602f80c71039017e02f8ded05ee37946a18de919fa34ec13e8d4680bf043c6ef8111020200a41ca80bd00be427c0f684d709a206446fb41ed85ee37940118df904ea09ec1408de91a8a34ea0c8cdf303da0dfc0c8405f8056044408980bd021e377c0f5808705ca0bdc6f2805f018214cc011801d04ea12dc06e820f1bee122c07c8de904f234ea107cbd1179e12fc6f886251a96310a060c01d004609d406f9130817b043c6ef81eb072a0444080801d004600a413a8dfb0182037c06e84c7099213146f88df71be61c1c2cb80bd0f7a1eb40c8ce1b1bcd02f62648df7098a37cc2cb80bd213e1c940c885cd036a083c7f38de0818337ec0878ddf03d60bdc6f2805f010e0b9415480c10a66430c39290bf072614bc2418df119722a946f78439054a354469d44838a5e043c6ef802b003a008c13a854f1bee1eac2ca85971be620d426c8482872709d40a740c18222043c26184c1097a37dc6f88df31fe60302154c27505521b840a742a99bf6043c6ef81eb072a0bdc6f2805f010e044c08882e5020200ac00a802917a22f3c36285ed1c36379c1c9822106fe1dd43d782a9057a19546f98e330a66427c0ca82550b2a378c7ec823d1bee1c1c53b4e338222043c015801d004609d425b84c3098212146fb8df109b23fcc3fb4775810e0b9408087751fd2427c6068195098212f42ca8df11fda37ca70dc38d05751c768a680770e39383e1be82ba85d303f407c8d831bc10b9617482e505ef00a482f42e99bca007417b8dfb04ea132c1744e03875a37a26becd451afa03726b1c35906b6358a082c2f70a6a187c08242f3860244c2151c2f3054537d607c807e9b9341b46154d8f844e0b3415a4d81850237e213acd811bca363c69d8df91b9209d46f44dc99bf236046d0c27b1bc9363e6c78df89b2308cc15d4d8f9b020a046f24d8d81d603a46f082e71a75360606280d720be005c1128fc91a76378c1468df8883714d420d4c79859a0c8a463cfc91a750b9e6fc807d05ce231c14341938616064a393c4571cb23ee2173cde505ce19e66a18de885cf37946fc83b304fe37aa004c6170606379c17e8de9061637ec02e82e505ce1c9c00486790d1a37e2004c0db01ae1c1c6c0400783de01741ad800521861dfc884800904c50016002800718f1361e2978617087210946f8806122e1361617282fd05fe37946f6822106b6041613189670209360e0ac8d3a9b03176c6fb4d7d9a7603ec0ac8de09ac737ac6afc3ad1bd9357620d8d51888a37e26a5c0fd01f211546f08d3b02e637d26a3c3ad1bd5351603180f701b92cee3858b3a85df022417890c285d30ba41778de91f86379a523c7c3148d0a1e6f182871bd1350e13d8df89a47126480e4a5594aa34ea47dc4c11bf61ffc47d84e310f533f66fc827584ea0efc6f14cb98c3e0f04260841c996b014409a4caf925a321e50581230bbd32061498c7d850a3caa15fce711cfe0afc740453d8a8a14f43624c7598ea35f477d815f1d5531d6643816102ee3a9a4b1c92912bf1c2c498c71312fd0b0616082c3057e380a160cdfd05823aca45bc95f12c522be49888b7024222ba498c11d023e24c2639ccb902e2057c7544b178782290a41dc055081d1e3e36486cb0f1e20ec2b08569136520ee3c786cb162e20ea3c7c6c70f1e20ec2b2823f16b91e3e36386c90ac215a43c74c6b83fe0462595c64b16552c5e2b289c4948b0a2c7918f4b04e636f2145c28b050209d46c3428b9e1a0a346c9428985123c4c14a8d8085130a241458d9c929325245228d4704f6350a522c281052638ca4a4ce411c6e352a13bc277129229122d0c2010b42420254ac211187a31ac69e8a9504f22c5a635cc6b05020a4c0a88ebc98d7348c13d81511ac530f661e8c6b1afd31be114825298c709d41408d8c97973ab46398ef492771b041a38345065e0cc41ed8057005d166627b893b0b312ebe2ec8bcb01b9084663182111aba) (ReplayFast.packedGroup 6 0x2c9451086cd0d4e1adc35886b5028a271c08288230fe6058a082c12f069e0d942b881050dd9058e36686b50d621adc35386e1144204040a289c7025e0d4411c8e1507ba192c30341458b6a051470a83dd06d60c9c69b86fd0cc62dfc2cd897e828b0dac1938b250ae2046c19e875f105a045e32586ec821f242c54941018dc22c9451086cd167e13e40808821021e271c193871f028a34dc676811716bd051659f86e1164a13e436681011042288408789c7064e1c7c2b888230f9e0f746868afd1a6e045c5af83f90141045e2f48b68821f2cfc08086e1164a15c441187cf02d61adc1a786e1164a1ad42b888230f9e045c415874f0fe6288435386b102860dc4087820b042a0ecc0be814f00ea2abc0a2858d1d8d05161a882390289043e087816282d72cfc08d812f20362bf20b1cb250ae20d4411c81dd08b2079c2c68591028b041470a83f907ba181c5af41178df616ec2dc8ad715fa3ff41ee83e518122d7a087c14d029e29047f79013002a03140cb81d506a216ec43183b882031ad43708b250ae2288444b8ccb0d9a1a9c35b86b10202271c69b83710dda04142c6864b0ca62d7c5578fd520ce3fac676865f048e2f4c5fc86fd024a043c81c81e7142629040ea410f842a07240a78e2c8203040440286e1164a288435386b1064e0dac69b880715fa16e437e86610cbe198c56b8b5f16fe007c4bf8ba714e104063708b2509f228843c288250202271c3bd8a2106d60c9c3708b250d9a15c43768d37067608e42fe8feb16bd04063e888250dc22c9451086cd0d4e1adc35886b51a6e0dc42b886ed02022bf4082c12f1c2a16e41a886fd0c16037a080cd0d07ba33b406fc64b16bd030609889a500bd02f6124813106a102e60178fa307de3852045c669003d02260b5816302ee353203bc30d14c9018e0ff8bf280bf0cb41a8401d99f633da002c01d000a043a00ecde9003a37e202ec2fb18f1009e03480dd004e10c200ec0051a760a041468de51376378a002c00500ba37a2002c0f9000a37ec6fc8b7100c609d4265801c80bb00146fd8b7100c609d4003401d81ba0c2c6d040059bf2001430b86191be203e43934005800a37946a18cfd1bd100160028df91c26372c1434005a23237c42608df9207237bc21e83c1083242fc030866b16e20b9c6f08063000a09d4316801d008e089401785f30d0637744dd822d2092078c6f48de71bda3634177401d8cd64464316822d1bf240e46f18df5223237c42608def087a0f0420c87b11fd203e45b882751bce0a1c10f8c4105fa131426e8df306460af4151400d808e4102004c4451485001e07f82f2800b083c6f8800d1bbe001425f84b91bee315c6f9400580be377400e802304ea00146fb8089000e37ec26b82e8800f017c6ee8015017237a40038de102b23fc469d4007811200146fb80b91bd2017402f8ddd0012379403b82e5041e37c430f8007011502e60048d431bc9022602e80091bca083c6f8805f1bba0b9405c80bd1bf6187c00380891bd902e606d805d001237940028df7041e37c402f8ddd020202e46c68de905520c0417d81451bf6379c3a5861f1b9102f602e80091bca017c6ee82e502020c341838ded1bce07bc1ad887880bb00246f280051bee083c6f882750a5e01746c680771bd2036c154830105f617546fd8de70c3e30ac66080de80bb017c6ee852f000a37dc00e802300ba078c6f087b501b62262044c2ff0cf1017602f8ddd0012379402e83591bd602246f68d431c05022602f8ddd001237941ad805d818201746f480c70012379400a80bc80bb00246f2820f1be2017c6ee805d05ca0c0417d8dfb1bce187c0449065185500260028df700be377402e82e504ea030406d830306120bf41858de71bda37a46fd808903de363413281b301be21fc0048de105ce34ec25e861700be377402e80c105fa37a46c682e50606379c04483091bda07bc86190bf041e35746f84009818212f41818de701120b9417e8de91b1a017c6ee83091bda07bc00a8159001234ec6c3904081bf00346ef820f1be216542d287ad1be503060028df700be377400e802304ea1ed42648de101ba03e46c14077803a008c13a80df08f1001601480051bca421c6f680051bca06446f48d8d00be37740f8820f0b7e00346ef8117005209a482f8cef0011001602f8ddd000a0d6c0828dec800b350c6f4820f1be201dc6fd861f0182017c6ee81f10a6a0b9408084d9000a1dfa082cd431bd2017c6ee83591a8d03061078df100be377408082fb05fe379c6f6835b03da1faa03bcd431bd2017c6ee81f1041e37c429a82e502020c0406080770efe04141ad8de101170ec46f64077801a377c01580290112022c6f380771be504166a18de90602030402f8ddd03e2083c6f8853505ca04043bf821d11dd01de26882bb03522a02006c20f1be2017c6ee805d05ca021c0f482f71bca00346f482211b1a185c03b8df70a6a12fc13287b70836107421c83c11bde09e41528d3a80ef04146f68023001a007411082f700be0604716820f1be201dc25c8df311f618ba03bc1051bda008c0068de900ee007413a8d8d04c6037402f8ddd03d2021c0c0805d05ca04040158015181a42341d5837d1dc6065408c8595091504160068de905ee379402f8ddd06b60412006c00d1bf6017c6ee801d004609d41808d7d04c7))) (q (q (ReplayFast.packedGroup 6 0x270609789090d8638524dfc12f12121b0c29343978cc22d1a12fc32b04be0e5c1af49b58afa047c13149919ce6355c1398e6c930f04d41a842cb81320b2a4c2c143195925de0978e1492cf16c44df42c192ee22d40b082c0929f1b0c29549458166075248fcf3905023daa48ac12f1c2a23ee361834e91e3198c5a348ef850a3662300c5e70c6a180246fc217129d233e02988ce91931c2c15448c7918e2dd43268ab8918f190c31c8ab491533cc413e8da6914b1b0435b86bd0d8618bc80884968eff0c143bf48998e2a2a1a44bc66507fe16dc67f452d8b7214b2449c11f15fd22367c08f7d0caa3d7243fc5f1044a183a43ccefd1da205646de47838e1623c2355c6ab0f0500fe047803e8ca31b240338d2e8c8f191c32586510ca62aca323c64720a62afa323c6470ca1218e38588c290bf1c2c4bf46cf8da61b3a42ac71110a9142e7d1852a8983018426090c08a131bbc362850b0a1200ba258c4b11145215e10688e290ab2bac4a248539fa62232416c0c501b213ba415c5c30b822a82412ccd30dd920760088748902f3e347af86551f0d1ebe3d78fd290272c4c2bb8b6e90230524240c20303ee0eda08ac1d503ba16d438c40d19382045406885b309023452403c0ff09dd17f62978db10ad62ab22fbc5fd0bed1eb633387ad08222fe2131c3e51192098a402cdb1153e1604591462b8d6e1b043154803815a19a474647eb9e3e1afc07147d3841a15dc74347c5899613ba3e0c01320891ef648a857512011eb63d6860c8f5f134c66247ad9246093430a47ab9cce3d9c756420f8652083a3d4c57d14210bd65b58577161d0bc617a82f11e5d1e9e28b8b9906811e1622d85d719891dfe35b86af0d7a1b0c6c8477b8e261c44590477988ea16b208ac11503611b3e36a86cf141d1dd63878b368edb17ec36f8a3c8ed330045aa463d81fa18f2154c5b905511d963648b0689031204452471d84f21c72384c4550e11173607f85cc8ec316dc3b04283a1120a0a115c22b204d1d6618e90148e9f1b847eb474b8b0e261a0e9c66303a51d262d8891e8677073419d472b8d621ae4340862f09aa1bbc7f68d6900051c9e3318fde862f198c18b46d98db21d22392c337183d1c761888a848e13131c3dc45c595362aa42e28aa28e0f03bc45146cd80a2407a341c43d162d19e60f98707179919c6184826a8cdf198c42b466d8b723832227ce1d07c2113a0f4c1fb03d1196e1958bb48c93109437084fb0aa518fe2f387d28c7b132c03b463787fe33b2303c1230a2d17f62fe8b850ce62e222fec66f0ce22e0a2fbcb87171e19b45c645d59dfe3b4c0ac8dbe8b9b132c42f45a58afa2bba20ec5b70a490b0620e82c11c01166e32e8d028a9f17b44fa45338ab2041c3f344d984c2050c1b144d18c7a22a21a0c329068112f67798ebf02b2364a25cc32b102d0b9e03082e68927158446f4289a0120ee2138c28904e106861868493040e076489181a10755124e2da8d7689172d5c2fb9007002e04ca241c3f71dbd11e631b8c8c80d301a462e4475835606c410085a6883b02541608eb1058a3b1220dc3d5085d106600b802902691006095812509c10f6607780b4873f048c4294393897611d21c0c051009a076a0ccc10d03310df632c8b4d07010dd6331906086e3248c125816286d704240d6433d809630ba19dc0ef05f7012c05842a98b6216dc15482fb15ca0cec2378b54867716dc154833b0bbe16c459b858706063d6c5b7820d158601d44308d7a86770aa42db8ae50b620bec1548b5508de13e45b785c11f421f943bb900514790c0e7f387b885f72e34154cb7f0b6216dc154871316650aa62ef851d0a3e16dc2d886fb0abe0bec3898d37205a2abc2c383030552271c1bb811d06762d7c11f864b13690cee4d58f5b16ca190474b42a986062c9427c86d3112e332c2d885b70df628841b8833b16be26ac0c88ca516ca372c154864104c23d4a19dc64b0dda208c3f98817178e0c9460b43038bca17a46528b5e85f716dc17d83018e262b5a17dc51d0a3e157c3898d3705f62d7c6768b6506021b4431f85eb12fe026424987c50f82209439a86ed0cb60d9414e8a71103e0dd44e3430185f62d7c44b8ccb0602271c18e8ced16ca1b4431f85eb0606208c1ba86ec86071bec3b488030926196c04a829b05bd0c06125819085f719241f085e9180a38720c8c6fb032227dc1a842f78a1614247d842f38d96345463686c485d330045b74289948a09fc1444271948a0a2413e82711b150b9e58b84c10e550b96014801504a90aa61ec848885470a8c7ab8f2d04e6376a151cc631b3e0a3478a428794461db213ac6df0c96159457f836f0e11098e1f286008443100468b421d8bda224a107c23f17dd07c62128c5483db34840f6857d0b062b9a0f7c4c5093e121a0f6cd21164634842bb8aec8113261404481ed1c9a05b46b341ed82c2055c6ac41e99fce176a0d9c6c71931065e58685eb0ef1065618e83b482bb057463a419187e610142918be882fb0cc4092899082d70fe429486bf1949058e3338612828b0a7482c41178b22149a082c5b90a4e116c70a41018e161ac435381010b6a04145f08d36820b28841b88b5f0dc22c942b886cd022e2d7c08286e1164a15c44118d370dc22c9457e84f5028a2d7c1f283e314da2b5a0a2c7cf0a222bf2082c1010dc2) (ReplayFast.packedGroup 6 0x293e0628bee879b07c418783cc870b0cac1c2496196162c444b08145149d28fe09789c11c2a093c68649e3840e0e823efc2d3147d0f4e01683d30fbd19262c38648914b1b2c5b888a4936f093c10e48a5914a24462108a9a8e532cd427c8b5287d31c44488400f801e1ca41f445658aea15944db40df81be34da329c58712e119061fc8d06871f1bc457e43358d861adc61a862a81bf1904080833520ce037a19accc10201068e32984e50ca6137408080df0ca62dc43d6802b002a1044331831d1eb2137c05882df031a399456d881503460e3a08cc3350a0e051c0d181188d5f1abc45241b796fa06dc4f18edc97370ed41db821514ed270e23789c294131b445044b978d820cbc1988a2395023292506c12f0c65267627b8b96930f06a46744101820219024a1c02d0056006412a89868cf316e433c487187f60fac54d41018202194c78b80de8cf31b84212858709f614cc319450d89020edc103855c85ef1b0c19887e684530d341a9812b1535069610382030aa9040632980df0cbe3fac5b881a5003e0e7c26e8adb19da0fb417b8af3042a19e4114865d17de0ff4128887f03e2143424288190bda1b1c385871316fe0404538897f16661b1414e8cc88cf3091c5368a2314190e7e06380c50192085c1d5828885ef194c5e980de834b0e7c06f86531e2e2f4c5b88feb19da0ff41f684dd090a197c2728adb048e21c40f88cb915362e6c33c834b1f9206942c681ed0b7a17745a341a585ee069478885ae8cf3091c32f80d70ca613945b88a9b17360d3c7e481ed021a04245b8858d0bba3a242de85af0d261ed482844c3898619e249bc34d069e0b9465a490581ae0ad44314631865e18c23f4c7e90fbd218e1d48f848dd31a7c30246e796ea18f61da863d07790e7e32980df1e2e33b47f583dd07fa08e4128822503e20e7c373836f0dd21c2c49b46e98dd21c2c4b246e990c60c9c68b46e78e16250a1cfc6e906de1c2c3738a0b19561e243a3839f12023ff4482439f873e24b2374c70b0dd21b9c50288d9073e26720f8c6e103e1351604c8e269a8704dc73749c38656270a504c6d30daa282269dc66120c134ce3898b609a2f1b9c4eb4c4198820b724ebc12313ad345607782de9a1b091c52a4d098b7204bc4d089bf0a4e14045364d03823606040e04cff8cd2216267ec3f3065e2d32576c6c915d933be7b784451b71334e14183b89997047c0024cc58cca3272660c37b1855194e32985c8997334ac316484b81ae0ea44254871937621c482f4cad8e1632663898a208a331b1c3048518992f0fc44994c8d93a604d262ac04d00a20772629c5ed18aa0f2462945a18b42046263cc3ff126531d652a852498c717bc27f8ffe98bb2a043084af98afa160c57c49f78cce27da62bc5ef0be22d32621c0c5064521ee06380db09d91f1643d87c497372dc454089230c19190638587130c822d92133c267192e2e6a28cc5190d89310615782de985f1b046174c37801a0a9430a4c2f8452183a615cc9f16e23d6431e81948f5f17bc3d74c1f8bd61d0a574c5711cbe2ba260cc02d0032095260bc4cb0d261394606c03f07712dde3258b76980b1c4c5b24bf98c961c2c5bb4bf389f61572267cd35099e2f425bbc64116ed2fbe10a85b5033630425f4c52708b614aa3cec64b0ca61e725f0c67d14ed2f4627e85b1179f1de408485ac95b72dc453b887101b9260e48e898301322b6a355c7130d5516ae06285aa979b085c0eb40df8e16037a5d7c5b10ba52e6636486c50dea149a06fc71301bd2e3626e84e501b92e165208dc4969b04c45a642018bb608042d6454b8d7e152c3144b758df61a5a2d2c5710b492d7e2b885831649106e263841a92231c4c4884b4d825200ba590c50509e52c5e0848134961f20542b148bf8b9222fa54ec1f9209608624ffc6611939172638589fe8b8717142e185c915392c1e05685bb03b12ac63308cc28b3f0cac14e859e93870a744e14059831213e402c4479864e11e23cec6411561167e23784f903121e742cf4afd8cde007a02cc059174d14de0c4853695db13ec27948e791da160c47348d1853a234216bc1dd009e0b5a575c5b913ca149c2808a4295cf3ad45738eed02c23a92573ceb51ae5290e52181da957f37540af8eda956f1c641dc4ab5956e086a318c41906a103c607880b48a1718c4285403f8c6200fa284c6310a111b3631886cc8f5b18c43d6463d8c6218f217bc63105ed0dc63188370833318c40cc44e18c621382279c63109e510063188400832318c40c842f38c620bca144c63105112ace3189096948f18c452340078c62001a03bc63100ed02e631880b8924718c44914aa98c622eba49dc631127509663188258837b18c40de45638c62158a552c6311d952a8e3188e94954318c46a74a378c6228da40ac63110292a6e3188d14952718c460c4a858c622fa224ac63109290e3e318838e927f18c449f4a818c622fe2524c6311491297e3188a5e8f6b18c43da47ff8c621ffa53bc631201129b63188fb094cb18c47d940dd8c620372017c631005d29563188fa28fbf18c47d241a7834e1f7a522c6cb1459201605b8bf7009614aa2ceca970b3a2ad22fec5fd1009290e60781dc944718c40958d32942735ac0b88eac9423057c0ad8d7e941f092c3338d9a93ef092c17149f58cc221624a7c94f06a1)) (q (ReplayFast.packedGroup 6 0x12b427385cd1a56125e1f7856d092e2ab2256c13f05da12b4273456f9b6215ba25ac8fb0a5112b62db84b4886b12b4548417782ee3d1c0b08ebe82ef05dc0af8ec08757207c1d542c39d5e3aec1618dfe881b103430d861d1ee510367a186191e990d56639843f089628447b842b59fde2e1209fcd37027e0ad44d881d30c623544612807f06ca0d4402f80c5064203d42c7806710da0ae41dc8afb116a0e5446088b1117222cc08086d50dda1cc432d42b5827e18c469b858f00ce17741aa840d065a19ec02f8c31081220ac15a440d86aa04fc31886eb02ce34dc09f863106aa103437583b3086a197c6cd46eb9056417a206c7591cca3d621aac13f0b1e019c2ee86311a6e1a541aa832d0cf6017c20486eb02cd10260e987ef11e10d5669b813f0b1e019c31886950e4e102421a83b91fde17741aa8407081a0e5a1aacd37027e163c03387a30c621a543938409086a0ee47f788bf199e0d541a381e6886b10d469b4409827e163c03385dd1a6e197c30a80d51d121b042f78351094e102221ac0670b1e10d445f462b985a32e221ac5dd0d961a4c40d8a13199e131c21a862b06a92116534864d020229d45bc8981053a01d46d247a3996a0572375c319075a0ad41c546958e02421c1dc45698ad2324c6c482791e3915a679c88ef1e1d10be4ab8954881b129c74c81e6866b014c206427d8eb206541c3834c827f003409f842f0b16019c69b85dd04fa0cd41a283550837333c45f43558fee131c21a8ced12850cd602a84f11d121f1c253824484fb10bc2c580670bba34dc365827d0cbe19843488695126e101c1da86c30d6e41ac45f862b155d09f609f80fd196a10bc2c580670bba34dc3658b470f8e035c0fc824511b60ed42538693066a33b44dd8e5d06aa333c13e89f0866b019c2ee86cb126e0cd420d442f827e34dc18e82430492163c03385dd085e23c2256c70b151d10be42380fd0f8e3f9c415905d09d207d415d86eb0f4504fe422858f00ce04fc1dc8fef03cd106e55788be82ab3f041d582df095a091209fc15500ce163c4228d37075a0bb418c8d8f1f0a04fc00a801900aa22fc667842f01b206ac1e8cafb0bbd04fe0aa8d37063a21144dd858f00ce17741a286cb1036106c72e831d0b1e019c2ee83650ad2333c54b810107a204fc0f345698dc615a220dc6930d9618b420d8cb90fee1acc652894282ab211465a8154908b0d2c65a858b02b915a6253884488371a4c20d862c84fb206c3498a0304fa35d45fa82810ad1280e24d8a029aeb09f46ba4a13894e101a366c0511fba1b1436685ef04a90d6624d8ef686af0984546435586ae0d547b68ecc86ab0d641aa8ed486af0d5c7a74a119422284a55fcabf1ef113c6278840c9aaf26ec82483b4955f397466749c98caa3e724d1c02b003204d2454c32d00be2bdc0298b169057031c06b8218902f139c2b68d168d0f357440b843f1aad10a631589c908521a1a2e2cc4302b90a56263880681f703ec815821884ff06b4694427d84fa357413f89a284fb0a5413e88a91eae19547a945c38b8617144158aae9ad336946eb86551b9d268e4d18d969acf0a0c1da4d6380a601541a94d5f877a2a7654e83b49abb37446d386551bb510ee619843a997732ec6de47e98d7e1ad43f444eb81fe13aa6accf9f1eca19547cc4d579f2a3e3c32a8f609a1b14841f78d0c8adf16042b78b22950b2dc45424d51984a00341a94d4f8cca21626a6cc25001a0a941a886c30a512f9606d80c91fce2f922f9c6c10be617d4556cb4d069d2a7e39987cc952f019c54f88ed152e2ab44f9820d17d6047c50c4d4b8286287a6a3c80714f20ef259ac4f51669319606d90ee97130d341a780511f89270e1fc89b71356406437d834b13851c565c4871516cd310e7f38a7885ff0ef41db83a105fe310a5b0c4fd15e20f2c2d649c3848e142a34fc69f0a290b865158b608123024404682e0935f17ac27b89c2935b1bbc63249a19342253c2028a848ad336dc6df86551b4515962b289ad0ad226ba68bc77f14da24fa686c221069d2bc627e8af11a6902f612583f901792c2e585834e894b08fc2524d098bda1d92680c5930fcd315e35b8bed8b260bda550c3f31535251619584d8925704b4093892290cb2a64097891500aa2192463c6b705ed107e35b82f7083e2a6a1b8cbed0cce183c360837087a33b6c0a7901307a207dc57e47af82ca3c1a1b8cfd5154105f60a78a41202603140fb894482c72fb40be87ac81c7038c57a8c57125502f65fe837102c61b0405e42218d8608823cec5ed0f5d152e370854a8edb1e7446346d38da61db249fc77f127d325e3c18fb495272a4c51fcb01147d2f5e5808d0886d30da45eb49bf8b7226fa3bfc5ef192d0e1e1c3877e99d333048644cc9839e147c09b403d8de60b8c01e82e0998300545df86f50de21bbc02180451485060e043818292771b0c49d41978ce6065a1b8cbed06e1158e7c18562946f28dc1144cb5a0260534198834e97df04bc6804a9396022a4a5e9cf8b1f2610fc6ec47618d860d1c3b044cf97a2121406c813d099d2df63e18b5380a6103a500c6e1084a13ec2c387e692c325845004b2d960224264e0887112112c463778b2d0a0613ca585c6c30ec31d84110c32f169a088454d4afd9d363c1c0b28dd490ef01f443b40a58b060292506c5b91419) (q (ReplayFast.packedGroup 6 0x281c2ee80af068a2dc408a86cb02aa093c12381a38bda09f20aac26f0b26281c2ee80af06960d145b881150d96101c27383cf0772090c1248f590cc623c413e84cb09d219fc31180f302aa333c47f8afb15fa068c47643cf85ca281c2c984e084df0c0c27380af022a0d14137824b049e02dc6698d0904ff197c13f42af8c862482137c0af0696045413782af09ce198c13f42af93a21bec273827f83963162137c11509f602bc1a5834516e21b2c37083cf04de392c4d387ed00aa14745238b11055d09be05783450696045427d89670a561bec1dc826f002a09247fa84e718b2031c062827e84df02bc1a58345022a13ec29586f50eca17941dc90490dc21b2c7ee83cf04aa139c29583b90df6157c62c80c701e6055415488ff0e1609bc1088165187909be658891b11da1934137419788de065a137c91b089e23d20dcc9cb196210fc708800504de06e472a43cf8a522e6402a83ce87e321ac1e8427d93122c84017426f9cc210fc73140e39aa609bc6aa40af96e2045413e80af01c6164c31886651dbe0fc42018a9b005e0d44083879d0c1d106e35f86c10d6617bc3ce8351156a14ca0a0c0d9043502be13e8b71015e0d443b08593140e05043238e9b1baa310c3d7414184fa2dc405783510ec2164c19886bd022a19845a38c9d08360ee441581410f6a3f1a20dc59320863f1c6bb8b74881312a442c40af815e164c20d40af868e09f45b8811517fa04c405783af10563f9c2568c4313ea0396234840908e502be13e813117fa045427d834716e21b2c1dc80af0c8e0a8421440af877227d4234904f08e60a0c05780e5045a1026137846a832306444d0427d84fa0d44197840889c30ee41d784d5a086079a25ace8b02a63b5a13ec30304f912b682f826b005a31b457644878dc21d3c27082f2867b149437d861284fb0cf413e859302622ff408a84fb07720d1c5b886cb050610a6279867102cd09f613e841b8c621864503856884fb0cf40988bfd022a13ec1dc8a6b068e2dc4365828309e609f43ce80d509cd09f627384fb04fa14943f684098c32059a13ec6fb1ff6059a08ac27d027e0034612904100fe26c402f8015042e03dc08a83b884fb34dc2c8827c87a704bc2dc81d713ea0fbc5198ef904aa2a121e5c5b90b76101a13ec27d027e0f2c05083d3025e26fc33b852687a704fc050827d00ce101c2ee8396879709f409f85b90b760284203427d8b2210241e5813f07a6245403385dd168e2dc43308c2b04f9102609f83d3122a019c20d43d3827e0f2c05083d3069614b403385dd11e210a21e9c13f1382019c1e585dd11e22d1c45f8b7100ce333c330827c879704fc2dc858b027e02841e58c2b081204fc2dc806708510f2e204813f0b72019c2dd85b50dea1b2c5b88345079622fc66787f70d1e0f4c3124409827e16e403385bb0b6a2dc42e18409199e017c34784d5073e13a21e5c76d155e0f2a204c6f508122dc409f85b900ce16ec2da85c3199e09f600f839f0fe904fe09f827d0b22353213ec591090e12d402a827d069634dc09f84ad0a4e1aec27f89f51d12102a256c13f04fa12d41a585b705aa09140a784ac896b04fc2438d3716e21b2c2c882d50bba196c25a856f0a4e3a245a38b4d079218642ee8691103618b43b685fc8c331bac34a456f827e34dc24382d50b2217744fa8bfd029a148c16a8591048a12b63e381e6890f09f4256834b1a6e04fc2c88c4f0a521afc65287f70fd2121a256c2d50b2212b2119c6190de21b2c1198ac110c60daa256c13f095a149450b85c309fe15ba256c13f04fa2dc469b84ad0d961bd42db85b10b22121c2e18ccf0fee1a3c27f8c4f068e1892347cb750632091434745c38ba616442e183cb1e520a346e946778d7613fc02a89f508150abe60180032112413c1574619865a2bdc482836a895b1864256465b93ea005c01687ed150a148c74446198cbe17c430944ad8cbe184c36085ef095917f67b5858f990237522b7c7f7199d0d6e6b5835b1b3912d636184ff095b2d341a8427d9aa209f224bccbb1ef10eee55d870b15790c561bc836d13e509f609f86cb04fa0d341a986bd062a27d41dd85231036125618183bc877709f41a686bd027e0c544fa8b710b220b5445f8ccf048a131c3e38494870f25cc4a0894b12fa25ac29b88c084fb0c5409f859105aa17744fa827d077601544d3824707e60e1a1ddc315027e164416a827d077633b4214cc190fee106a1ddc4b5090e04c41238c63070f2dc4256431584fa2f946a342d58ade17f213ec13f05aa09f418a834d065e0d4c0988b71095a1644507848707de139a18ac13f05aa0d4c098834d062a1bec33386690b221b0c29287c100d21aba18ac34d065e1adc35e86c30cf61b2c741831505ba0e1c6c8882b07750c561a6832f06a604c404684ad04fa0c54380842885ab0b5464f819503f21f1a243c76d090d0b5609f824b05aa092412185910eda121c27383ef0ada12b2243ca17079615bc55743cb8bfa170c2e98f9a85ab0b541e5831d092d0f2e09f82430492024c25683cb14aa164450b841d090e3f9c1de44ad95362ab224bc3150cee29cc4dd862c85ab30ac16a8243027e139c69587c5092d0b5616a813f0b1e1bec1da83bd03f209241218219018612b22c7c249048604fc27385b71c9e12b62c88c7485ab090c09f831d05aa) (ReplayFast.packedGroup 6 0x191c52e831515722fc44f941e1822a13ec0058353069a2ff45b881310d6e1b0419782f7005e34341ed847d1a8d07562db8397022a1abc3b2856d0be503ee07d82fe8373164c407801909a610c40a0c1410aad00ee01d8d36836f096c2c985548347164c5c4855482ab081c2c98fc681a303642e8836b1a7d01a66b18068811712042868a5f0ab900ee01d8321048a086401d83210d960a5c122811500160edc1d0881f048a086c67887f519ee155201dc00b092900de0f081e30672262c21b400b807600dc00581150106164c097808b196602e632382a0811704bc35d8e1507de0ab435c86b116e202841e983af09b60bca041cbef140e177201dc037022a1bbc35d86b10072000c3788c65209e13a201bc0370016335c01b800b0b760e5c365803b145a02ba01dc00b006e16ec5b881150d96020c0aa8593231200ec27d82ad148a0b9405c853b0346022c25984a101a1068e0058cc3006d05560418037001616ec1cb8647022a2fbc5038f6b1baa29140aa8c7c810700dc00585bb072e191c08a80830b26281c7b581a30696330c45f827d095e131c53c8d1c8347191c2c74037801603cc01b41978f3a183201bc0370766002c36581970796101c37e812f05ad065e27381150016020c2c98037064209ba01bc00b006e03ce05084e681a31d245214037801600dc1e584071c9604bc08a84e7048a0e3c4788add0f92348c81881dd11061ee201bc00b022a00dc2c9808389f625da01bc00b006e3184137403789ce002c5b883af032e1fd40798037069607740ea86fb073e23fc00f403783a6002c5b8801f073d002e08a8037075a002c35d86b10dde000c01c80030dde3fb445f84990b9611ec21e82a080af3fb43f3802b1f2100e6251802b0911002e36580830072002a01dd1890b261d841a84039895231c2005c083022a002c3bf8d4f198a24cc2c985ed0f3a20d47dd8bdc8017020c01b83b30d9600ec18e86690c8e21642c98a071f123c1c6ea80e700b600e41d98f07075a3dfc0f2831b063a0af424684ef0372173425b8e4700163e7201dc03b010600dc02b80af9d1e201a02bc9f50b2500ee08a803b069625c401b82ed0766015c4358a0707a1015e01b811500760d2c1d98971140e079a01dc083006e0eb41d98b71022a1b2c057897106a2017c31886c30d6e0cc417b86950706131c0db81b900ae121c068876d0d0a281c74d8e471e563c1c6148f63034600ea0dcc4af0fa906de24e849b0df902be0418037075a04543658197015e21ac10d854d0aa2371406b80c5083a0bf445f903b0646281c42241a39f2e27247b140af806e065c26386cb015e206c40340af898e00dc07f834701060ecc08a85b70b6613bc3188a071286173434a88351fca214c2a58233051e211445f409f8d823cf2041c083013e0d5c36580af0c16298437e40af813e020c057835716e206442c940af8a423a6204fc357013e092c62d409f86ae020c5b881150d9606dc1a2824f048e068c04f854507aa20d204fc037075a0d5c0db8247051e3e14365811516e20d1412781a3069608e404183b306ca13ac7448ca50d7e1acc2f78923079e21ac2a180f10abe0c4434283590b2616bc154809f020220fc0dc82ae813f0e6c21a83bb1ab2223404f88e50e0a02bc376439b83721a1c1cd8bd2879f16842ae43578d9600dc0418357080e147414b42fd85fa30d21d1c1591d850d5e01b83f1006e06dc1a589bb07662dc436582e509d6206c349868f048a18b40a4876d04ff0e8c69e41b7806e0fc401b80ff01062dc436584eb1b66206c349868f0b26280c28f893b06a1020e1ab827f006e2dc408a86cb10ea0a5c37d83cf068a093c12381a30bae00dc08a86fb079e092c2758693048e26ec1a580ff075a0ecc67b8a030aaa0a3c435808307a2239c0db842e8107020c1e8844d08863a4c0b28f04879f183c663841a86af045413f83570c22406420d427f806e09fc1e789a707e30c7427343cf84fe0d5e01b80ff069604544b882ed0766281c3fa8cf707e2155213fc037022a09fc1a886b705ee03fc3fa427f806e1b2c13f84070a460a5e40d84e684ff00dc07f826f8fea065e13e88be815f208c41487670ede0a5c05782cb04dd02be4a982611271027e55c89f315862a9c36e8261032d020e65880830b02161448940839ad2027a01bc0af006e0a8413f83af0006119404182a1117e10f4691847a84ff11cc1dc904904f611aa01bc037188609fa0aac05509e100de13f83af02aa02bc1a58b71022a14bc3308b4713ea20ac7f384e3094e126c2c98a071c3e1ed47e6803f117e00dc1e7844b096900de6ea8f6b1efe3d547cb8f9b1db63ba407484bb006d09fe0aa80af06960d145b881150d9609fc12782470cca32cc68b877f0346164c50385071b960d5c57e83cf132e111441a8f0302ca3a421e7cdaf04f636621abc357077109fe13f83b887471eac0b28e5084ff02bc0aa834b04fe33ec204859284ff02bc0aa834b068a2dc408a8cbf140e09fc28382e50cd20d5c3238afc86af1a5c27184db061a0a7c63580dc84ff055408a80af069632fc50384d4813f356c6b88d991b4a352404f8dc084fb333c6198ce1087509be1ab89ea836f0e8c4e581b7000a267c30f80991519092629e862e82ab0c0c1378593140e02bc1a58155049209fc27342498eda2bf20aac26f0b26))))) (q (q (q (ReplayFast.packedGroup 6 0x8842a0829d131d08867998f1904e636a2069c70b1f5e169458d86ec814b1bbc365822080d30adc1a683651a6e029403480d300b215ac3ba40a5814a1b3c06f8282856f0d4437182af001618c42c6813513462a041a942af8d9604c4491800b07f2184c37986c504d6295462882b70f16418c157436b969625920ccc117148601340cc435b924608dc284435981b212120d5c0b7016a00540d5415982b22f2c1ac835b1b850d6613983a286a701143ee411787022d12059c12f0b72045c1a48a43016603148188bcc816702cc579835286af01343ef43558e222be21a9c04d13810d261728bfc822f002c0978a930b722f5c2c38116868b2b542bb8ac686732d4c41d83508647210450b81b713c90c564db89110d5d0c261bc86ec85ff0c74331800b049613944fb84b10c290bf653e89e711c629645288a8709a22a7c5f542f784d2372c834414f9fde053c0fb88e085d31c4c4fe4295913229ba141c6ed104620843f1878d052a0a0a16bc2d702360ba216bc35306ca0b5a176c96b01322b32174ca0906f2215406f86ed10461f3c3bd8aff1f5d0b8612382e0858725f450f8b6304620b0a14ac2950e2625e44b4893d128a251a14ac0df0dda208c3f9823d16962f1c69940d381a62d0453a8189123502961c38229047a0a52034c069014a08f42c1857112d10a0e389828284d7384c1358309055d05667778eb902b2362a161c261058503fe07f84e885c3248c51142d783da282406f86ed10461f3c7d783e911261dea157c82b07710a5e130829d1e6104060c48ea280b301644be4069820202943898297178e1fc439a80690ae225a452b8ba716290a5e2b88b1e852b0a541c3822900b20a5c15787f1178e2d2c5958a7d124228bc29b8b48855f1e341578a151692298c58c832b0dba1362157c7350fb20abc5d389f9115a2b32157c9e7115a296214bca83165e28d44938537169d01665918a6f167a2d9c489805915a90a5650481010dda208c38987f30fc60a0c5e382e085072b4458e8b591672299c48681891725045e123824f0a1629541fc811684df16ec401404f9486013c56e423397fa2802118cd4b164505560aa859c84532b645bc8a751236289c5a089810b3e2c9a110c4cf07ae2f420f3c60514b6179c5c140d396ba2d0459380d3144d06ae06281aa83cb108c27641e38b1a118a0f0c5e70c41075627e85b1025e2f3a027c04f0331073e1c8890f06d506e606b8958836f0fac5a641a5966e050c51e41a3880a2a820ccca4301660314818415d91960b720aac15516060f7c1f18ad882ab0f841f18ac68257212414e8868822b1b043618cfd067903ee59b8b13175a24ba07bc88901eb1c2c18040d18e1e2d8a057ca6b18ca446c2ae40a79e7616a2045ca1110f1020e1d48dc480ef300417487690b822cda034c5710b062b2a031c6b70d861c6a01dc70b16bd002e005800d184a017c03f80c501ee03d4013c0c71779002e01d800b022a009c35e834f025e164c04140278076002c013806311e20c7464f8195039e074482e8215060a0eaa031c02700761b2c51684e6804f00ec01380a116e200ec0058027146e00ac40b402796e200ec00580271a6e0ed41de8217003e319403b8c770d2d009e01d800b004e01a4057832100c60d3c09584f10b2622fc365827d0fea16ec40d4063801600ec5b880af004e0d2460c8a9b009a018c06c86c10d6e1b0c1728069022a052446a85931c763402031ca7700c62e6a034c03b00162192013cb710076002c08a8a9906a60d3411481250d861adc034831906423404213842b004e2e6c417815480d3002c01d834d06a6049454c81150d6e1b0c14a8d008077002c01d86bd069a1bc46af82ed022a01a45e186ef0d621aec00d80391fda136c0458d6680d3002c01d86bd069a01a412580b880d300ec00586f100d1006e00185cf050626ec00d406981f62a7417f403b807634dc0348b7100161b9c1cb40699a6e029c01d800b063a0344034815d06a501a60688d37063a00ec053806902bb20d43bf8c1880d30344053811500d2002c0ae40d19a6e2dc418c80a700d2002c08a86e1085a29dc24080d1069e055436183b70b26297c2ab40d19a6e002c18e8b71014e0454370806903320d240684199822a10ac21686e10d960d3436186c105fa17343b9415d869a1b0c35b81b881a3075449b40a780d200ec0058115014e198464e80d1077a3ef40db815c81a301a4005811501a20572045c319011629da068c00b00d2029c5b8819906920454190859303463efc1db81a514ee03441d041d586921b2c53286cd0d8a041c2c9879c8333045462b834c814f01a40058115014e057662b834e814f01a45b8803b0016029c68b81070b261712053c00b00d2029c1a4864702b9029e5b880a700161b2c1a686c30d6e08c4138415d8b26281c5c48abe814f0454034800b02ba0d3c1a680510832029a0aec1150dc22fb2053c6e10332164c29940698076002c08a85b7072e05745b881e1014e0d3c0348cf8814f04540ea889b0b6e0e5c09881291a2e029c2188c4504862f92053c5b707de3064213887d014e13ba0f0cb71022a0d3411084271a8d075621585f304421d920aec03b00162dc4585803b16e204a468b800b007616dc1cb81d503c2372c0f186470252310c416814903ca34340ae41e598860d545088dbc83c7) (ReplayFast.packedGroup 6 0x1c9423c406d9cde41c4713406980a62fe40ce870b00a628c464b86ed10461fcc036806915bd05ee07c8c5882df014c3c140fb809603ea0aec6b90c2504d635f892b1c29043604f89668203081469a40ab83020e12029cd371fd602ac36380530cbe26b47ad810101be2a24389885f0e1608ec5998f2681571d647ac807189960632029c37900e202ac1748d3700a6074c442831d1fd62db4134813480a701c469b8feb16da09a405580530e1636cc564890112ca0434584411581320984711405380a601c41c480ab80e234dc0b780ab022a074c4f684e51146341a08ac0ab0aea05ec03880df0e1636cc0ae87bc815734dc7f58b6d04d2014c055831d03a6221408a41838246060a055c17b02de34dc7f580df0156068e1ee8d0683071a6c5ad86ec815702ac41186ed0d3a1b444eb88d28157408c3e786070a2202ac458417b80a619140b7c1010daa34dc06f816f0dda208c8118fe1139d05be2bc85750b92037c2728d071146074c4e7815d8e1625fc56b8099047638c20acc12320663f82086c26104760264711407180e2014c248810c827f0dec1de413580a60452086c053021a34dc0e989b10eb208b418e811586f60a42086c10d06ee014c1b78644821b043438981150b0a254208ac10d01be34dc7f581010dca1c4c11d8115155627bc1308cab064e1e1c0b7876f06c6058414c41158e161c4c56b810d0202037c69b870b0e2632b411d8cab0f0e1dbc39e85df1fd6045414c826116c9045622482c6821b257c69b8feb01be0404389810d0dda208c8118cab1959043636886d514350406029880a813f2d5c267405380a60dc4080809f00a5040669b805306a2002c0e984e509060bea07dc15d05f6031c15d40a585622c3a029c053003e02947f58d36814b0294069cd071a6d02960298b7100160ff41f68a9b06a2049449180d500a62a4c1aa805316e2002c1fe83ed15360d4408d8a3706ca28c41ee8a9301be1bb441187970f9e145c388896080a71c2c0294059851e0eb41c5405396e2014c05280fb0016341c196805f0c622bdc58b821d1462046c33d836501be1c447d78a3b00b22cd406940fb8c6222a2052c00b00e3190469b405396e2009c241800a804f0de4029870b0e26009c56b80df192e01be385806f0daa24b42be81a680df236450289b50afa1a640d3406d834e1bb47d48134804f009c029870b0e262b5c656800b04661c2c5bb85870e26325c2ef897f16ca09ac04c823d0bce09847878e23050e0a641ec81731dd5014e656800b004e014c02c806d0699016602c800b01be18c4134806f1a6e13943dd8d0702ce2a041d983ad020e0562037c35100db2e5c69b405980161b2c37085ed198e0c544db86f3191a0d42029c00b09f60fe45fe874b0b0e08cc19e81150d660aba013c05300da01640138331065e053438788890bbe325c49486190462026411e8dfd01e2449c0b3406d80b2009c1988325151624bc5728993013201bc036814d014a41c40d58bf712ce0a0a037c059125e2b944c980991516009c192806f00db2cdc58984f5147a1b7c453892f034a0db407d811f17d6159c3e687d70f1a1f6438f87510eaa097c1b18539078e05ec0e08223097e01b4038818280df0164013832f0d821b0c0d1833d05720aa429590712026040202cc02700a601641bc8331029a1c2c64b86cf0b4a192c037822120e20432037c6ed10461f3c037410d84420f64893827e80df069c47b8beb159d01a65a5895c80b30164013800b0d860cbc4388069169a10843574069929e23242944059804e014c005832f10e20cc40a6826900b20d1c1bc87130e1632b45b28985164901660a6896703621c2c3898c97195a177c5388b3f12fe2c940c4827280a7009c3608331065e3174005402780a601640348015016e0d4408d81070016043403780a5004e078a086c107002a02dc01482b9020234dc7f582690e1e0b0a080c92f15ca264c0d2854101323802034c05900a6005405b835102360424086810700160d341b2806900de0404013c72f1f961eec39c8026826b2c241b58b0480d30d9408d86cf01be01a47f58cc70df63f44069870b0e221ca2034c0df06ca046c36782d71a0e0f740f686ed10461f3c28b892c80b32ff4029c06906a201640ea90710236053409a804500a604fc052800b03c7078c20981ed125a3ed41148acd12d6195c59742298e1e17ec27a85130f9a1f646a58538827f087409f41d580b20d4403490710236053409a804500a6002c1a689b706ca04060f184130e161b3c2d2822103aa27ec0808a2883ab07543258275034e2b3a0eac1d5165108864808ac915de281458289650132050c3258e0a83ab050c5d441018c96069a02cc35100d2016437785b103aa34dc5a384cf107a00b430c86910c5902964978ae51326069405282a680b305340d8822102020a0c387805904510a9e04c8dfc85072a2c4978b55034a02940c48e9e82030d440a681b1044241c406f87130e1629c41418101047a3ae471882a70b8e2362080c8eb12ea040446142a79d7238c42e382a685072d0c4c1891d03123862139c23d02863a7a110c0690016270c1a640a5970208f44c940698d960d443718069014a1bbc1108b7d001604d44d180450b1a1f72110c6e300d20d44052800b0c6204d454080451a0e18c415c826905ae1c542fb868105fa)) (q (ReplayFast.packedGroup 6 0x1fc349827680ff137c7a08f431e9606d40078e35010e364c01980e11e9a1a0c3d890df013a026c24782bd05163d141b98c191ded001e22d8f4108aa3d0c1e08f4b16e210e40208ef3001e38d40438d9301c2021407c871d1e6a0a2c1d8809300ba085479f8ee505e2001c0e281c91e9a39d40ea815303e63afc03f8f4881272dc47a1800f1c6a021c6c980e1010a010477983b1042a3cfc00381eb1e9a103417c84c0810f21840208ef3010e1d8c73a40879e8e40e47a080411de603e408d81571d7e07dc7e7852d010e16ec0538f4501262acc262887b14ee1b9a053cf47001e38d424787a90689021e08d80411de63d1c0ab8ebf1f9e003c43581da801f003c25780411de6029c0e88ca719521bf2035c81b00873d2c1498f34801f003c021835704e1010e13b800f80823bcc05381c71dca021c0e68e75020603e44d88043207235e421c846108ae3d042968f471e963d0c28780610782003c79a8c2b09da01ac265868d1e99029e0208ef301f2086422c8d9300b621d47a080411de632a40ef81f503f607e40fb8ee51e923cfc75f808702a639d442d833b1e6a123424f80e905d63d141e184bb1a160e4a03fc1f720b6150c08980a70ba501ae57c82f4808303e40358d9300fe3afc0a887bb1ce9003e1df8a7b1e1a3cbc02085ff043e003a03fc06b1b26036c73a81691e8e118407c807e81b701ac6c980f90ef901ae035820b097a1204035820b01b503e607c80fd018a036e7798d93097a059410d8e74819f21fc18740cb8452032a040c6b9109e199c79e860d07ee12ac067807b0102031c0d782de819f126400d4037806e1172061c0c30b76199c06d90028187024c06180cf16a20eaa06dc77f049a036c5198109160d036e2dd86c70cce085403e80db17f60c7437e8aa5050e1ac435c82a10c4e336c26686290341036e056877f0b761b1c33382cd05fe036c1828c6d19a10eae4a683f709dd0bfe36381af0df9058e005816305fd057e08e8369041a057a1d1c6050e8e1a7a1d0c32b028a0e643cc877117690e7e5b98f7a87371b7436b8a3c833b06744e64397802e209a0d0c0df0bed02363ff808d03410a2651c82291449085e144821701b90e2662a8250870f0e1c82a823f12690e1e82a898086fb0e641be438584760612148c29110250e0e6568a3c8043197c010438187020e0c6e6827b1b290e0e14982791ea10e067b48dad05023cda1bbc00b06f50dce65285ef1ded0dc60ee81d9021204e21b7c6bd06a1013e2dc89e5046a14b4280804e86d736ec2cb8d6e86c70fdc050435587f228fa1a9c241065217a40c08c7f20ea277c3cc4347884a1b8429943398d961f0c19c431f8cc6116403f831f05c50b6e1168e1305b50cc60dc81ad15ed0c9652a8528862b014c1ff8ede86131e841de407989ae01e2180cf43097e3d22095c12b11390bf65b982a085f7141456287230ab90ba664f8d3685cf0fe409a860c85630ac416c424d882200bc126893e85b30de44cd42d79a2a3102158c70f0e260ac2161c65d12450ade4cd870f05630dcc4ee42afa01e406a154c4fd0dde1b244d28c1282e311bc792415fa016070a0adc15b1ae6057c752415b82b605c46b042a794160484496412d8e1e2a2a080c5b9025a233c70a40a79482029a059ca41020202ca0cec9d90c6a275209dc9c518ce26ca068cae507ca2c4a059c5b100d101be0688b8680d313f4053401986f2037c69b822900161b2c03780190abe04ec58085b9025e0e3c5968fad00d2149c57580b30d760b6209dc19d003101a633083f519e50066114806f1a6e006403482390e1644dc6568bc70daa1cec414830880331b2c2dd813b072e2dc41cf82a70472006415042a78d7a0d443dd82a0852315f47ed42879cf2001a141c661200109d6358891684e700b4610426b94d634940eb406f81be01ba0d3c6d5193101be03781a7001603d626f8d3680df17e407a864b06f201ba12fc741038101be69b8229004e08e412f82430cc61c2c03790610c323d6c1358a310e2632b45bf8b3316ca17a45e38261050e1cec14c8f4510520d2c184816d1ced09ae18e8b510cc6090c0058f591cb619fc16f8b8d1cca0ea460b808284bf08a400580270e060b94385806f04be09ac500814c84d71c4c65685df04be25fc04c8a011c16050c592425f9462372c11c8713195a177c4bf8b650132179c5158261050e1cec14c8e3510520d2c184816d000908a606f81a681f703ec74140ef87ca1452013c06906ca009c69b875901de074a111c0991c0d009e034836509222dc433d8026844318e431f421d8b622d820ddc5b115e101261b384a4807b14bc36940199f9233a422c8047002e00f435e804506a21bd435d80490a562ffc45786f10572320c64886ef00321bcc7468489192a2f6c2478cc1188e06ec479829d11b9078e17c84c283ab10f417341ab83b207740848718830715e40c1416f871e34da077cc9f032a3f9c0778a4880d334dc034831d0eb2074c116845902cd045648585da80d3037c03481150356002c5fe8233029a05bc38589310e2628845928143047a3ae20d5c0530f06069e3858713138e28848398b68822b1c2c0b7892d0afa0c0438981a70daa2882034c06900a61c2c0d5800b16e22424013805f20e21e0c4988c05047a1c4c65689cf04d6045456b41ab8f061c4c6568a0b16ca) (q (ReplayFast.packedGroup 6 0x9a011c023005634dc013c375063a0e3c06640258cea01ec07681dc8047006427d8e1500460094079840a804b05bc27d85b9002e02a44c683171a6d008e27d85b900321b2433480c3055a28cc7f18023063a02e2011c4fb055a02b4334816f011e2fec08c88c5005e067c67f8c490005006600c858709f60d1c4f280a68033008c319802703ca0fec0fc81330212042c0b2801907f20f740c587930d92122c10e89d3004a073c466829b0bee01fc39a8b31107101fe00c806f0fe21e04650860100fe193c1b48288804b0e5c08d8025047203ec3318090804b079c3fd875f04ea198c14a83410061008e01181f902ca00640f283f9004e0fec1f587930df604fc012802f044e0dec0b482d705d104fe37d8165003207e401381e507f21e4c0b482e30e0e04fa0b4c31d012317dc3408168804b00a40f283f9004e0fec12b402383f2009c0f283fb07f20094011809083f3062c0e9c66f1a6d05a61bd82b1073d05960f283f9192d046681e82e2819b303c55b407195ae1c2c56a4027941a07941f585870f2613ec228903910ea231c038802717fa08cc1a887e7019a1acc5b881d3169a08dc15583a50bee0a8a038c58703ca11444638a0d10ea40e41fd83eb07f21e4c12183231f6e07e4319834f16e201c4053c0a71f761922038c02f0df603340b281190f8e07ec82e807116e62bf41088169187907ee16683ad0ac5059637d81fb20ba0ecc18e868504022dcc41c85f71aba3c240b28e9c83f701c443d82ba83f3090c0f28b71036d079632981f90cda07fc3cf8e0d03ca194c0fc834b03f64142100c019192d07fe0f28e0d017a0dec1de81fb81fa0c220fcc1f903cb1e4c3298587063a0c6c3dd81e508c507e670686fb0ca61fbc171418b8b0e1bc43c986ef0dea3834601800318ca1ac427d86bd0d722e6481a834703163c6c2298f5905f9003600682a0817302e437e41f58cde139a048c1330c661bec12b809083d708541dc403d8bf600f459b41e3902a0e320bec13708b21d8c1b8414f829a053c00a817c828305040f141e984da08bc338838a82832d5c09b843109a613ec0a041e3831604da0efc23f07ca0cfc3c387890e760e8a0e6c26106ce001a0e4c6711c260ed2071c99101c60a1413c8e6a83770984035418b89f614ca0c1c3270f7d004e012801304a105d6389891882b71c3c48c40498bce012411f863917bd03366e582da81031aa45df86f30dea3be41c482d30c0607fc377899904ae02045f340a5819a02920a3c24f05c101c616680710d2d04b64bd8a1e823b060c496410d801a0c7a060c65f05ce0282059c3670709027e1768902813729640a189e680d326f44dc81c9135101160ef8b7b1a6e1bbc27e85b106ea01144ff8b470cbe01a40978be880d324a464b823d16fe17a44448587016616c427e855f0bbe201404c8069065a030404d8967069e017c1ee845f1a7201cc45e8c3106222a5204dc099047a026c08d809f041a070c3ad875d0ed61d340c58bc702fe0a4c165409f81362c8c04f81751a96381204fcd4b1bf901a644489290bbe02642d884fd100a325c11e8b7f0bd20d24059877908ca241c1ee8967099e00b460c82b91bfa38940d2829d0e1e29ba022c5b110821b240228c970cbe0fe40e68c2709be0432022cb7f14160dd449485b10b0e01142ef838f1a76293c0348353025a29ba022c58709be282c08e81b506ea24a412080b30b6213f44028889013200145ab809f037620740a3818103d204cc0e089a5008a1d6c0ad86a481b7036c4a041df9a6e137c0ef8b7e82bf02640af41df8b0e157c0ef8ad51646287c3968b6e83bf161c3878b370b821c3c44490570fca1ddc4568a3c83ab060412f4129825204c41708640839b197c173404f803e013a0e4d057106d06ce116904905b9068600582b0833b0144823417788da183a0b6c00b18bd020604081b282af17bc309404d87520ee2025c04b009a017a0a3c029130d04ee363854e8227089c47e40f9870e3c8a06dc23d144d026e450836d0135029e21286e11402161c7d3409d86da02741bc8a1e813b1c3c04dc3791479024e3ab82ca810f2874131828d1845021635f86090a5501fe31d819c80d70bdc00340478bd619cc023405d8d560e1a023c29d06560df2021cd3709ba010c69b80d50be23fac134816704e21b0418e8b71051e0c642728d0707fa1acc363804701ba1e147dd814706b5011e5b880d50d82341c1fe892306f60d4453b83b3075a04240838208808734dc019c0331a0e0ff42728fc880831b441cd4033808e3f242728d36801f08042e940098aca04ea003c0411de6021c6c980071e8e05dc0b6825b1ce9001e0078e35010e364c070805b010a010477980f9000e08647df81df03f207dc7a48f3f1d7e002421c845508b63d2c7a183011e8214d41e08417217e430c17c82eb05e23d3479a828b0d260172004c0411de603e40038219194e32a40438d9303ee3afc0a98e750016332441682450cc21bf2003c00f1c6a021c6c9803301c203e40da8007008613bc27384c7098a132c2468f431e8a3d3404e83c50e6e42fc0048f4a8087001c0208ef3010e364c6538ca9008601fc38485bb00d501fe7a68f4b16e21a2c0078e35010e364c070805b010a0104779840d04ee0ec479f81e31e920c643da4043810e364c2e68042800f021c22a845b000e) (ReplayFast.packedGroup 6 0xd400181ef006e000c37a86ef0de61bc408c82df1892227c52140378dea0ecc16981d903ba0d2c04040358dea1bbc37882bd075e06ac1d6904904d600dc05180ad05a211cc01a912b0e2e43ac04685e10e561a2c7ad80f30976173a061c027018604e400183af075a412401b84730e561c5a09cc6ef1eb5049e04e8476823b1bbc378900d13c6000a052c09d037601ba016c02d018e0292085c11f17d6159c50c41038cc202fa022c0450b21019633180648203009c69b40098012092207dc009206d03be004898881d7002451640e980122332073c009184d03860048c348197002440d40bf80121bf2059c9dd06522a2a057c0cb056d02a642b8918814f26ec43f822d20be09440638c4080cf00fc69b4065801226b201fc1a10016080445f803f0142037c505811d139d01862d9836080ab1c2c0d386ec807f080402a80a10cbe002c617803f0bda3fac676863702ee037c11c80130cba096461d8225027e0a8468486cf007632e433f867d1c9213a406285ab0e9206b469480bd024d00fe100865f1aca015400588bf062a004c32e883500b600fc05f86bf0c12248c13e88c9131900fe100865f00aa002c18a805b0226359441a80df047228c40d088bf18f2183409f82a118b20c4401f80bd021615fc48c8e210e1628844bf80b316d100fe00481a1075a1bf401f851d1ef1016e19081ca80ab009c100403f834222fc2af8df5092e33bc220844d1b6900be1f188be804b0f9437480ee801307240cf8009004a118467a80090d4e1b2436586ad03da14bc0578139020e115c2ac400980aa00bc0048d3703221be437b86970992139401f40559a6e064437c86f70d961ab434b80551c7e0dec0e940558322061c004403f861a00fa017c065005e34645e0402f80121b1c364802f00b6015468783c90ffa0cd461c81531835015602a800880b700bc45f844b001234bc02ac6c90a7e1622017c02f1a32346a017c6c9117e11142c98d2e80131a9c36486ad00c2002445f802f00aa154c0338d1b088a194202ac02f001222fc030805500b501963648a0680b7073c0e6405580b6002403086c70d920f241ce805480b700bc00488bf00c20644671844d19d501561498285193500be68c800980c234dc0c8800901f6064437b869708b6115426f84e508721b242c6852f1a2203ac02a8cd919ba33541e084bf03e6105c3d890bf211a00bc07380e118d23f34054833b036a071c65e8c07189a0dfc081818e805f07cc02d819105de00bc1168cbc80ab016c0748055097e0a4c6898d05101a07cc17581ae80ab0a4c68f40098d5a1a9c0328553014e0184231819100aa002464282931935029e0308191014d01960308065020234bc0b08c3e8203019435386ad0aae0644364810103da338a080c29300c103ee67382931a6103ae418829e80cb01840328d3703221bdc34b84e500c21be436486cb01d631ec6758fcd0e42064c13c8cb681d7018469b81910dee1a5c2728b71052631a40c981df194501960c88173014d018635386ad00c201945e0855701f50196364858d00c2344422a8d1880c32f140c88bab1a6e1b2437b80651782163429785471776018425f85930872139426e845b0d2e2f245db8b71101a0a7c3db8bb305d607cc08080eb173a07dc5518adb0616037c0eb8ba480cb06445d586c90dee1b2c07d852f00ca2e540839025149a2e441718ba1058a22da07dc6c903d900be0c881f3005e03ec1758ca281c3064407480e117c5077e0c8828104f62eaa0ebc61d00dd015602a81910d8e1b2437b86cb04a609cc443840f095604620e9c1910c79073e22684491a250736687844b1a5d002636386c90d9600243c7823f15d22c9a0e4c6cb06f506460cf8190835f1edc08041919a6e1b2c1bd86c70d960c741298190833f1b2c158419180ba32220c5c617039207320bdc09d1b561e0487a814481f3094c07c4175847a2e02058cc411cca005c0588118804f009c1bb8c2a82c7002c1bd8308804f30ac013875904960dea013cf5909962d443d68015082213940b1831d0cce0c1c0ba8027102a3f020bac30709be1b1c05881af0dfa16f44d5868882c730ac33386c70dde1bf40b1837a82df027480b4091812233920b4ce2116ce25f40c2891882cb0fcc0ab413f8cbe183c2ad817a825717c44f041278922042e405882502e900be0178a7e820300bc13240fb805e430a079c02f062502be0578cf481db2b844ad829d149503361f2823f013a077c35086a30c0a307407740bd9f0a31bc1c540b997b2124a057c065181502a60fb81bc814f34bc1498ce28123247c13c82931ea9023e05e8355011e21044ca8af51092210c440886f0256219a047c08f07f20644123824f008a0c92047c1291a6d020e4ed8d6c8097012c05b402f805e1c2c0178713112901fe09b86c9207d015e11d8212807f081c554403990320ae41978350805f22ac387888e805703f43e3803f0105009e0f58216804b1b242c98a0719e9008e01185b9004e076c05684fb1c2a075c10e8c03004a0ebc00181d2804b00640d085b9004e13ec00c802303b602b411a81011c2a009423b81f4804f074c01185b9003213ec01385210dde1ae435886f111be00ac057800300722c1c137821504b60bea015c6ef1fda25343fa40278dde1ac43788057000629ac632911b0aad008e69b8023024e)))) (q (q (ReplayFast.packedGroup 6 0xec047874b1eea04ac320403b9a6e161c27d803b012e192410280c312de037426e81628187058401dc03b0032325c054c23d12c500ee2c3804917de01bc07a8019192e13ec5b8896301ee177c5a580990ff21fec3a087450eae0b2414d803b15a611945bf846f01ba03f468186328077161c5f784fb07ba00ec292811b026203740e181c1083e06040c48391015101260378c971416030c3878049030d05862c384fb068d057604e834282971bcc0ae412f82ea064201dc3dd0ca600ea091c5e9192d04661f28c96820b010c05040ed88de03b2080c995034d032e0d2870f038d030e0248382815b024400f409381ca02fa048c0091a6d02060808099033501f60d7807d0a2d01fe08c812301bd01ce179807e809f063c38781728037006c69b403181ba030a016c1bb033d006e01a812f01020fec2288031114a006c28d87e906a1006e0978b710036020422d803107f6229402785f508a202b443a80f5207200b403985a30c5a1a4c1c0894904ee024404f834b0a622fa45d78ccc805b04bc040845116e2006c22d803107f622940278d23005202b443a84e509ba40e41a885230466003c04986f103c6205401680cb1819024e061814d08ea1e440658167045a0b044b1404f87f606dc12a835080630f7400d808101ea40e40278875006200d412985df12c603dc04c82c71a821f2c14980928063325c11f803100b9013e097801b0102027433c85b909ba116c07a90390012094c02e8d23009e146c809837b001e2b9c7908161018502b659687e90209020600d81b1192d006e0978f17014221d41ff82450cbe3fac2f68405207200240058c6f04a2197411280ad1a4609ec140801b0eca020465c888b02961a4c666894919be027a097c06f025e0fe431c8c96825f06cc0374105825e04120e2c06701ba149a0b0c1c5189620040e8836b02c23ddc2cb8ee683a33a842cb8ece839b2cec09c85c102a1072603e892c837b112445f41b38c8622fa0d8c64d117d06be2bd88be8353111c45f4195882a22fa0c6c573117d05be2ca85bc82c716542ec41558b2a122208bc595036104362d4836081fb16b41b040eb8b5e0d82074c1a906c103962da836081bb16c41b040b18a060d82046c6ef06c101de3458d36808b01142c64075813a083a034c6dd02dd019604e8298805b005c0164063813a36aa018c009006101360058117165900ee1f088be804f03645c64009806a002400588bf0b26281c0868027195e04dc03a8d5a804f198c01a8009140e164c08685dd017e22fc01380eb0796055403a8dc6806b002418e803501fa0ddc1de4035863a00241ba80e5006a00ec0b180e880770d84632904d223613a467f8bbf211241bc4d88790806b06541bb800980122dfa015c70f0075002626f8f5900120c7433184dd1e362384015818d05ad00ae01a80bf03d607440de905c8013009c64b85e916a20c743318f5909be139426e866b0cfe037401580e500ca00d40f58215053e023402684250dc2018c2aa855d0d7e06cc004404d86c201dc0d7874301ed00ae33184e51eb219fc5a884dd01ba19ac18e84df004e325c2f48e6901620a6c40a804d0cb2305c7e687b5005620240f180110ea61b0c03185af00ee0d840e481cd00d1073e3878382839b009c64b85e9007a07341b083750376009c64b870f124a03441c18561064e323a0e6c59500ee073423780f6839b00f43878151070613e41938832839716fc40e80768393067c82b8070807700ec43940a580760292022c03b0089071e01d8230816700ec05940a9807602a20ddc03b0ee905d601d817482d300ec0b440f9807603e2076c03b01d9023e01d808e807b00ec01e40db8076036a034c03b00d104b601d812c813f00ec04f409b8076026a037c03b00dd034601d80d082ab00ec0aa41af807623e203bc03b00ed069601d81a4835b00ec2a041ab807611fa0d3c03b10a1068601d8a58833f00ec591419b807627e20ccc03b1225064e01d897c832300ec4c9418f80762daa0c3c03b143d05ce01d8b8e82d700ec572415380762a2a0a8c03b166d04e601d8b6e825300ec58941278076294208cc03b13b9040601d894081bf00ec49740cf807625aa05ec03b1205021601d88d680cf13f41b0405586960012029c9ff06c100ee1008101040200ec03380f500a60fe45b88d37194a015404288c902d501561fc8ca500a204a4161403f879a08940f8403b8e1634dc10080bd0bda197c01f8ced07ba00ec7fb80cf03e100ee06f8379007601544118713125a1f3c7fe8b24817b02f408c8d36817b02f410080531b9634dc01388190e262464093870b16c9049e06f885f195a0a5c5bf40bd8402040469b82010cbe00fc08c805308ce044c05e83a707522e3208ec65d0d6617c41548330822f0b942dc812f01ea045c0cc819b18fe041208cc4df007d03ce4b3836081cb00d433740c38b4e0d82056c09d06ee001a051c075117d020600583f30bda009c06a865f18de3424315407d87be22fa01ac0350de601f41718459006a1bcc03e82dd1716039203ec6f3006a23a437880811d0601f400b83b31f92049a040c0ad08b202041d981268103116408e845d010244d44c583e702a210da040c6ef06c207bc3c8407d8dea1bcc3788e831df2076201ac035006f0efc37a86ef0de201f41dc8459035500d609386ef0186) (ReplayFast.packedGroup 6 0x2740278c8b0006001c2dd8102800f0274000892d190e350a001c09d0002013c004800312c624b407b85df190e0264036400380060274645804f01ee009432f8feb16da024c0378f2304ce2dfc0d581cd183e186c003402581ee24b40008c97054e0332001c09d0002013c00182a71cdd0086000805e80070274004811b12c624b407b80cd192e04148388d450bbd00060278001000607b404e8003196a16340658ecc803b06b414e815a80072dc401080030012002c0158937004a0072015cd570016007401285a308020d3a00ec09d1aae00740034021813a002c1a6802500d6007609680a5039d000e04e800b0066139426f804308ee00fc5b88e8900de01ac5cb8a65028e1b9c1a781250212041c0b780030116186c34985d480073efc01080ea800324b40278001003a04e40c3819f1a4216340e38037039a21740158ed91a5a000c558814e806f007409c81c70b1a067c69081870012064c1b28053006e24641d08b7e806f01c40c980ad056a012c11181988057159c15786d8803b04e4004836500162dfc00c81931232061c0238399028a1b6c195806f0f321e6c3b8873f06be09740f88f011772325a001c11f0331000602785770002046c08f80030e1e0072012c4250d5d0076004801916e2002c06f81910706054c5bf81ad007200dc0158041156201bc21286af06a2007411c8025192d00de004801902a60e0c0c8829d007200ac5588037020a325c0978024806f2ac40b580090032054c1c18191001608e40128c970cbe00fc04989af00dd00ae1b7803708e100960b580d11ada01cc37f87f1012a039487a80ab03b5000e0278001023e15dc004803d0e1e037c1c18151015a054c00187db115a023402980e502d63a245bf8c97025e02e2001c4f50f9e12e47fe85e507ba329404040018e1e009400580550aee2dc41b2800901be06441c180ad010e054c27b884d06561f343eb87e121ea1f643a888ad02a210945bf86af059e0e5400085e30b322674232816b00062ac2000c17f02f200041ae801d02461c7a012c00b00aa15dc1b28009041a1c3c0448019084a054c5bf86af0fa60234029802b02d6009464b405586ca0154042820d0e1e02261c1810b02a1021602a858d00de15dc044806f015a07a415a8085205202f202ac06f0012006402a80898e1e01042bb80df0706054c195808709ee21343e6871f0bd62dfa043c009011a03940298e8902d62dfc64b812f18450156004801900de15dc0da820d0e1e06440a987d300a605ac04c81c30eb61dac3e88b4b0a2e325c1ee8d071b660152041ccc7181208e41ee8a5280e70a74041406986c60a0c652405780ae018a032c52507d601cc017406188ea03f2017c0fd0e1a0432015c0b1027500962f483e5010d0066056802f001a1bc400c8d37066e24b40158e89192e017402f8024805700bc006801900fe01940158019066e00bc006816f00c21bec4968069192e0174012c15d0f0e1e2439d8747004a03da034c0b10de2006469b807f066e30bc021813b0472044c037815d07161e041ca878d00d101960c880df0272057c0b54061805e0064006807f12c6177c07b8cab03921e1c39e82c6805f006400686f11a6e01fc081806100ca00bc26f8925031a02745cf402f866e066449682d909ee2f545cf81590f0e1dbc26f802e8103325c2f48b7e80cb0cdc02fc02b00bd00be1ee802f112206340d481bd192e08ec0328ced025901fe0e7818680bf01fc0944023865a1e5401481b9205d007607d8feb0bda03bc53640199416040400680190dc234dc005802309be027464b80a90bbe258c496832d0de2012c07b833901320f947218e290696332a00ccd3714160404006800b0046325c5bf806f00821bc449689630bbe02a431c8b4b0fe21fec3998757003a040c07b809907ca22ec1648655003100760378c9712c62d2c3fc87410bbe0cb400e805f0c62046c57b89050302042481781bf0382018404c8070803b01bc64b896316961fe43a285df125a0cb41728795109640bc030801d01ed008e19686f1001a3a2426f816f00861e540748146803b0f94163401983c201bc0968221039d00360068c97003206c469b801906ee003400e80af001a002407c401d8032002a00dc00912c500560408084801b00640118cb309ce197c0118cb3003213ec6b2800d12e2341c6768ca50a56025c35985f10192036441a8c59003a2fcc0a4801502d9003632f80190142008c659800d003630dc181827e801b030c044851d0cbe00642a481490222003406a86b9017d003628c801b0019030e0118cb300320912044c0231966006404440978f4a03fc3448b748113197c0448feb054a0ddc7fd82708113182409f800900160ddc044865d1021008e00c80231a6e0284004800b0339008e69b80230032034c290879d01a901ce084847506b204f2011c09701860ffc202807302560d3412d810710d6086c09980c5004504ae00c837680e7030c1ff84051062041c1f980971246086c35b86bd04b613ec06280d9040607f4039802380463042061c21b0032030c33282448187025c0a580be812f006427d86fb0b72148c28f809701860cf40ab86b30be217b44188b4d0281030e04b81070a461bec028860d1062248a04bc51f0a461bec00c8196805300a41998ff9044e243c817403b82b6054a00cc0191a6e)) (q (ReplayFast.packedGroup 5 0x197402880c1026500660038d370002003432080190b221faa00ccd37000e000432080a1001a197c0b28433001601bc838802d032a00144b18a0b0476007c7154015803e2dfc71e80ed1c89002e002800b00260082005c005000e34dc000865f001600641fc8897080a30bc06a85f100b623f4133807b18b209c402c8014804334dc0038001000a197c005801907f2028420288970cba09641158c3b027e007400acd37000e00140058014803b039c01480dc802b0a8400088970cbe359400a80dd017d00565bf8001001a005200cc001112e197c6178d65001a341c65280f30026044c09a811d16fe00560aa81cd10ba3e640768f64801701bc000800b002a329435f852900020034022401580020fe40d9400b80022dc4060839713c219040d9400980ce00c2003c049000b0004005808f192e03d400680910692053400280ad0096001c0e6885d0046002404f8963047a3adc0a180148013325c000800d1c1238bc06d823d0286033a003c00b000a02b40488001011e325c000806701ba2dfc07a800d003e011405485df038a149408d83dd07d6296c01781d50ff10016000800d0016023c0488349029a03d40268963003e01142ef8db3000a001c06e806700c9001e000800d029a073442e81171c12385c0c4809a800b2dfc000800d007207140e6885d1c7a382414e809a8007035c810400180ee24b400381210002282c02780050002000c1b2800912c624b411d83430f0e1e2439f874716fe006407b80cd00fa325c272865f003a19743d98a4d07ce024c27b901b08de020c1488b0d00dd00760278005015a00240018365125a006407b80cd192e258c11d83430f121d1c5d88105034607b43d381a08033013c00480050002258c11d866100d216ec129801d017d005e09c818702f62462002c001026e0004657804f000a137c2c98df50146281c6ad4005802e00940158001009e002400183651416007c0028d7901e21c0c1dc8395007a01fc0c1825d01c5005e0008021009e002400c804f0012258c49680f7003e00145fb80f1016e02d43818017018e0acc15f81a3023100ae027800907b2009400f8004804b0004010c0211415007e4b185df013203da00ecbff02fa11a2001c001009e00240018253009e0004004801f0006166c0128caf013a0072012c04f0012000400180130cbe001c00c80e700fe355c0c5806f19da044c63786e71972243c5f0401d92c62dfc40c801d1cf9007e0278009000600041298b7f003e197c00980070472027443b84771d12024c373831102d200944f48185024d00965d1870f0165001e0008a0a80070004505804f0012000c11d89628007) (q (ReplayFast.packedGroup 3 0xc31b80f515c62dfc64b81b1141601d401d4003800200d40038005001a002c009805d04a600543788b7f039603dc00880090006217406e8067001e005c35b86c101c201e2004c1710011005e4b68003004e0452008c83d00221abc0874015800200d4002800b00ba325c00d80f7141602745bf8017182a018c194829d0f0e02ec02b873f091e2342009c00b192e06c4002800b000200d4129805d000200342c882d51e55002e003865f000200d47f58f17001a044c00280a119da2fdc2f68177014e19741288c531972007435a867d1a4e002c0e6885d0029002e06e8060800f02440038005000234dc00580190026) (ReplayFast.packedGroup 0 0x34dc00380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33058 : (runProg 6 (evenMask 217) (s33058,get4 s33058 0) p33058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h91 h94 h96 h104 h112 h116 h117 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33058 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R Z5470 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z6118,Z1756,Z1756⟩,⟨(R (R Z2581 u54 54) u58 58),Z6905,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4644 u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z980 20),(R Z5581 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1902,Z6352,Z1902,Z1902⟩,⟨(R (R Z2872 u117 117) u127 127),Z7120,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z387,(R Z5020 u127 127),Z387,Z387⟩,⟨(R u71 Z1165 71),Z5776,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6588,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3220 64),(R Z7459 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z599,(R Z5301 u124 124),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5862 u124 124) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2260 12),Z6793,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3563,(R Z7796 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z6166,Z1794,Z1794⟩,⟨Z2635,Z6942,Z2635,Z2635⟩⟩,⟨⟨Z271,(R (R Z4718 u117 117) u127 127),Z271,Z271⟩,⟨Z1044,(R Z5679 u127 127),Z1044,Z1044⟩,⟨Z1956,Z6404,Z1956,Z1956⟩,⟨(R u57 Z2946 57),Z7178,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z5049 u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u96 Z1228 96),(R Z5799 u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2177,(R Z6648 u116 116),Z2177,Z2177⟩,⟨Z3323,Z7525,Z3323,Z3323⟩⟩,⟨⟨Z635,(R Z5336 u117 117),Z635,Z635⟩,⟨(R Z1577 u32 32),Z5974,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2325,Z6818,Z2325,Z2325⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,(R Z5525 u112 112),Z882,Z882⟩,⟨Z1826,(R Z6228 u116 116),Z1826,Z1826⟩,⟨(R u20 Z2675 20),(R Z6990 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4935 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5706 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6456,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5220 u91 91) u124 124),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5826 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2221,Z6717,Z2221,Z2221⟩,⟨Z3386,Z7589,Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5397 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z6014,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z6852,Z2402,Z2402⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4392,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z926 20),(R Z5562 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z1862 104),Z6292,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u126 Z2812 126),Z7074,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4975 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u94 94),(R (R Z5748 u117 117) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2069 104),Z6512,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z3058 121),Z7300,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z555 12),Z5274,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1364,(R (R Z5843 u112 112) u117 117),Z1364,Z1364⟩,⟨Z2243,Z6750,Z2243,Z2243⟩,⟨Z3458,(R Z7671 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5424 u91 91) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,Z6056,Z1724,Z1724⟩,⟨Z2461,Z6886,Z2461,Z2461⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,(R Z5476 u91 91),Z754,Z754⟩,⟨Z1760,Z6128,Z1760,Z1760⟩,⟨Z2596,Z6914,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4650 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z984 20),(R Z5585 u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1922 u117 117),Z6362,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7137,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5032 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5782 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z6600,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3237 u61 61),(R Z7488 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z609,(R Z5306 u127 127),Z609,Z609⟩,⟨Z1487,(R (R Z5869 u117 117) u124 124),Z1487,Z1487⟩,⟨(R (R Z2289 u112 112) u124 124),Z6802,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3569,(R Z7813 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R Z5498 u91 91) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z6180,Z1803,Z1803⟩,⟨(R Z2660 u116 116),Z6951,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z290,(R (R Z4730 u124 124) u127 127),Z290,Z290⟩,⟨Z1049,(R Z5686 u127 127),Z1049,Z1049⟩,⟨(R u104 Z1962 104),Z6412,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2950 121),Z7194,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z476,(R (R Z5053 u117 117) u127 127),Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5806 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,(R Z6668 u116 116),Z2186,Z2186⟩,⟨Z3327,Z7561,Z3327,Z3327⟩⟩,⟨⟨Z644,(R Z5371 u124 124),Z644,Z644⟩,⟨(R u96 Z1582 96),Z5984,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2344,Z6828,Z2344,Z2344⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4248 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R Z5538 u117 117),Z907,Z907⟩,⟨Z1833,Z6244,Z1833,Z1833⟩,⟨Z2680,Z7038,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),Z4946,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5716 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6472,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7246 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5231 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1322,(R Z5830 u124 124),Z1322,Z1322⟩,⟨Z2225,Z6727,Z2225,Z2225⟩,⟨Z3427,Z7594,Z3427,Z3427⟩⟩,⟨⟨Z682,Z5403,Z682,Z682⟩,⟨(R u65 Z1689 65),(R Z6022 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,(R Z6861 u116 116),Z2413,Z2413⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4416 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5567 u112 112),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1874,Z6306,Z1874,Z1874⟩,⟨(R u126 Z2818 126),Z7081,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4998 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5755,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u104 Z2078 104) u112 112),Z6524,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u64 Z3089 64),(R Z7393 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5278 u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u12 Z1397 12),(R (R (R Z5849 u112 112) u117 117) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2248,Z6760,Z2248,Z2248⟩,⟨Z3503,(R Z7716 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5430 u91 91) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,Z6068,Z1736,Z1736⟩,⟨(R u57 Z2512 57),Z6890,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u12 Z776 12),(R Z5483 u91 91),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1764,Z6136,Z1764,Z1764⟩,⟨(R Z2610 u116 116),Z6924,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4668 u112 112) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z988 20),(R Z5662 u127 127),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6372,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u104 Z2907 104),Z7154,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5039 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5787 u127 127),Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),Z6620,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7498,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z621,(R Z5311 u127 127),Z621,Z621⟩,⟨(R Z1498 u94 94),Z5954,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6807,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨Z3575,(R Z7828 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u65 Z853 65),(R (R Z5502 u91 91) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z6196,Z1814,Z1814⟩,⟨(R Z2664 u116 116),(R Z6957 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z295,(R Z4922 u91 91),Z295,Z295⟩,⟨Z1060,Z5693,Z1060,Z1060⟩,⟨Z1968,Z6428,Z1968,Z1968⟩,⟨(R u121 Z2954 121),Z7203,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z486,Z5198,Z486,Z486⟩,⟨(R u121 Z1271 121),(R (R Z5813 u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z6702 u116 116),Z2194,Z2194⟩,⟨Z3339,(R Z7576 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z650,Z5376,Z650,Z650⟩,⟨(R u96 Z1640 96),Z5992,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2380 126),Z6836,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4308 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z911 u84 84),(R Z5549 u124 124),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 Z1845 104),Z6256,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u20 Z2685 20),(R Z7051 u116 116),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4958 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R Z5732 u112 112),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6492,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z7255 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z5251 u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1339 u94 94),(R (R Z5834 u117 117) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2235,Z6733,Z2235,Z2235⟩,⟨Z3439,(R Z7616 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z693,(R Z5408 u117 117),Z693,Z693⟩,⟨(R u65 Z1698 65),Z6032,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2438,(R Z6872 u116 116),Z2438,Z2438⟩,Z3710⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4566,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z972 20),(R (R Z5571 u112 112) u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1885,Z6320,Z1885,Z1885⟩,⟨Z2830,Z7087,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z363 71),(R Z5005 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5766 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u104 Z2082 104) u112 112),Z6536,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7412,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z563 12),(R Z5288 u117 117),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u12 Z1404 12),(R Z5853 u117 117),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2252 12),Z6775,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3519,(R Z7752 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5450 u91 91) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z6092,Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6894,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z5488 u91 91) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1788,Z6148,Z1788,Z1788⟩,⟨Z2619,(R Z6930 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z267,(R Z4706 u127 127),Z267,Z267⟩,⟨(R u20 Z994 20),(R Z5671 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u104 Z1951 104),Z6392,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z2939 57),Z7167,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,Z5044,Z436,Z436⟩,⟨(R u96 Z1217 96),(R Z5794 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2164,Z6632,Z2164,Z2164⟩,⟨Z3319,Z7511,Z3319,Z3319⟩⟩,⟨⟨Z628,(R (R Z5323 u91 91) u117 117),Z628,Z628⟩,⟨Z1566,Z5964,Z1566,Z1566⟩,⟨(R (R Z2316 u46 46) u61 61),Z6814,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3593,(R Z7840 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R (R Z5506 u91 91) u124 124),Z864,Z864⟩,⟨Z1818,Z6218,Z1818,Z1818⟩,⟨(R u20 Z2670 20),Z6976,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z304 7),Z4928,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1074 u117 117),(R Z5700 u124 124),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z6444 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z7213 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z5210 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1302,(R Z5817 u112 112),Z1302,Z1302⟩,⟨Z2213,(R Z6712 u116 116),Z2213,Z2213⟩,⟨Z3378,Z7584,Z3378,Z3378⟩⟩,⟨⟨Z654,(R Z5388 u124 124),Z654,Z654⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6000,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u126 Z2393 126),Z6844,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3658⟩⟩,⟨⟨⟨Z88,(R (R Z4354 u91 91) u117 117),Z88,Z88⟩,⟨Z915,(R Z5557 u124 124),Z915,Z915⟩,⟨Z1853,Z6272,Z1853,Z1853⟩,⟨(R (R Z2741 u54 54) u61 61),Z7064,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4965 u91 91) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,(R Z5741 u124 124),Z1121,Z1121⟩,⟨(R u104 Z2057 104),Z6502,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z3030 57),Z7287,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5261 u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1349,(R (R Z5839 u112 112) u117 117),Z1349,Z1349⟩,⟨Z2239,Z6738,Z2239,Z2239⟩,⟨Z3447,Z7639,Z3447,Z3447⟩⟩,⟨⟨(R Z702 u94 94),(R Z5415 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),Z6044,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6881 u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3716⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4630,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u20 Z976 20),(R Z5577 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1895,Z6340,Z1895,Z1895⟩,⟨Z2850,Z7103,Z2850,Z2850⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5014 u112 112),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1149 7),(R Z5771 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6568,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),Z7445,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z569 12),(R Z5293 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R Z5858 u117 117) u124 124),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2256,Z6783,Z2256,Z2256⟩,⟨Z3528,(R Z7764 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5462 u91 91) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1752,Z6104,Z1752,Z1752⟩,⟨Z2560,(R Z6899 u116 116),Z2560,Z2560⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z748 71),(R (R Z5471 u91 91) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z6120,Z1757,Z1757⟩,⟨(R (R Z2582 u54 54) u58 58),Z6906,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z194,(R Z4645 u127 127),Z194,Z194⟩,⟨(R u20 Z981 20),(R (R Z5582 u117 117) u124 124),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1919,Z6356,Z1919,Z1919⟩,⟨(R (R Z2873 u117 117) u127 127),Z7124,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5027 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5777 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z6592,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3221 64),Z7470,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z602,(R Z5302 u127 127),Z602,Z602⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5864 u117 117) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2261 12),Z6794,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3564,Z7799,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z827 1),(R (R Z5495 u91 91) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1796,Z6168,Z1796,Z1796⟩,⟨Z2651,Z6946,Z2651,Z2651⟩⟩,⟨⟨Z287,(R (R Z4719 u117 117) u127 127),Z287,Z287⟩,⟨Z1046,(R Z5680 u112 112),Z1046,Z1046⟩,⟨Z1957,Z6406,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z7186 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,(R Z5050 u127 127),Z459,Z459⟩,⟨(R Z1231 u84 84),(R (R Z5800 u112 112) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2180,Z6652,Z2180,Z2180⟩,⟨Z3324,(R Z7529 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z637,(R Z5361 u124 124),Z637,Z637⟩,⟨(R Z1578 u32 32),Z5976,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2330,Z6819,Z2330,Z2330⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4116 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,(R Z5528 u117 117),Z895,Z895⟩,⟨Z1827,Z6232,Z1827,Z1827⟩,⟨(R u20 Z2676 20),Z6993,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4936 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R (R Z5707 u124 124) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6460,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7225 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5221 u91 91) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5827 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2222,Z6718,Z2222,Z2222⟩,⟨Z3388,Z7590,Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5399 u112 112) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6016,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,(R Z6854 u116 116),Z2404,Z2404⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4402,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z5564 u124 124),Z943,Z943⟩,⟨(R Z1868 u116 116),Z6296,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2813 126),Z7075,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4977 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u94 94),(R (R Z5749 u117 117) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2072 104),Z6518,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z3069 u91 91) u124 124) u127 127),Z7303,(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z3069 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z556 12),(R Z5275 u124 124),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1365,(R (R Z5845 u112 112) u124 124),Z1365,Z1365⟩,⟨Z2244,Z6751,Z2244,Z2244⟩,⟨Z3469,(R Z7683 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R Z5426 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z6058,Z1726,Z1726⟩,⟨(R u64 Z2464 64),Z6887,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R (R Z5477 u91 91) u117 117),Z758,Z758⟩,⟨Z1761,Z6130,Z1761,Z1761⟩,⟨Z2605,(R Z6915 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4655 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z985 20),(R (R Z5586 u124 124) u127 127),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1923 u117 117),Z6364,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2878,Z7148,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z5035 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5783 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6604,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7490,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z615,(R Z5307 u117 117),Z615,Z615⟩,⟨(R Z1495 u94 94),(R (R Z5870 u117 117) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6804 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3570,(R Z7815 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R (R Z5499 u91 91) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z6184,Z1805,Z1805⟩,⟨(R Z2661 u116 116),Z6952,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z292,(R (R Z4731 u124 124) u127 127),Z292,Z292⟩,⟨Z1050,(R Z5688 u112 112),Z1050,Z1050⟩,⟨(R u104 Z1963 104),Z6416,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2951 121),Z7198,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z483,(R Z5054 u124 124),Z483,Z483⟩,⟨(R u57 Z1248 57),(R Z5809 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z6672,Z2187,Z2187⟩,⟨Z3328,(R Z7562 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z646,(R Z5372 u127 127),Z646,Z646⟩,⟨(R (R Z1605 u91 91) u127 127),Z5986,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2345,Z6829,Z2345,Z2345⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4274,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R Z5540 u124 124),Z908,Z908⟩,⟨Z1834,Z6248,Z1834,Z1834⟩,⟨(R u20 Z2681 20),Z7042,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4950 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5718 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6480,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7249,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),(R Z5233 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1328,(R Z5831 u127 127),Z1328,Z1328⟩,⟨Z2226,(R Z6729 u116 116),Z2226,Z2226⟩,⟨Z3428,(R Z7595 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z683,Z5405,Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z6024 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,Z6865,Z2415,Z2415⟩,Z3679⟩⟩,⟨⟨⟨Z141,(R Z4418 u127 127),Z141,Z141⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5568 u112 112) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1876,Z6308,Z1876,Z1876⟩,⟨Z2825,Z7082,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4999,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5758,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2079 104),(R Z6526 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3091,Z7398,Z3091,Z3091⟩⟩,⟨⟨(R u12 Z560 12),(R Z5283 u124 124),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1398,(R (R Z5850 u112 112) u124 124),Z1398,Z1398⟩,⟨(R u12 Z2249 12),(R Z6762 u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3505,(R Z7728 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R Z5443 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,Z6072,Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z6891,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z782 u32 32),(R (R Z5484 u91 91) u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1765,Z6138,Z1765,Z1765⟩,⟨Z2611,Z6925,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4670 u112 112) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z989 20),(R Z5665 u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6376,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u104 Z2914 104),(R Z7156 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5040 u112 112) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1206 u32 32),(R (R Z5788 u124 124) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6622 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7499 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z623,(R (R Z5312 u124 124) u127 127),Z623,Z623⟩,⟨Z1499,Z5956,Z1499,Z1499⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z6808,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨Z3579,(R Z7830 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z5503 u91 91) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z6200,Z1815,Z1815⟩,⟨Z2665,Z6960,Z2665,Z2665⟩⟩,⟨⟨Z296,Z4923,Z296,Z296⟩,⟨Z1070,Z5695,Z1070,Z1070⟩,⟨Z1969,Z6436,Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z7204,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z5201 u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5814 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z6704 u116 116),Z2196,Z2196⟩,⟨Z3372,Z7577,Z3372,Z3372⟩⟩,⟨⟨Z651,(R Z5380 u124 124),Z651,Z651⟩,⟨(R u96 Z1649 96),Z5994,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2382 126),(R Z6837 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4310 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z912 u84 84),(R Z5550 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1848,Z6260,Z1848,Z1848⟩,⟨(R u20 Z2686 20),Z7055,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4961 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R (R Z5734 u112 112) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6496,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z7256,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z548 12),Z5253,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1340 u94 94),(R Z5836 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2236,Z6734,Z2236,Z2236⟩,⟨Z3443,(R Z7621 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z696,Z5409,Z696,Z696⟩,⟨(R u65 Z1700 65),Z6034,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6878,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3712⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4568,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u20 Z973 20),Z5572,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1888,Z6324,Z1888,Z1888⟩,⟨Z2836,Z7096,Z2836,Z2836⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5008 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1145 7),(R Z5767 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6548,Z2083,Z2083⟩,⟨(R u126 Z3197 126),Z7413,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z5290 u124 124),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5854,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2253,Z6779,Z2253,Z2253⟩,⟨Z3521,Z7753,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5452 u91 91) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z6094 u116 116),Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6895,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R (R Z5489 u91 91) u112 112),Z811,Z811⟩,⟨Z1790,Z6154,Z1790,Z1790⟩,⟨Z2620,Z6933,Z2620,Z2620⟩⟩,⟨⟨Z268,(R Z4707 u127 127),Z268,Z268⟩,⟨Z1023,Z5672,Z1023,Z1023⟩,⟨(R u104 Z1952 104),(R Z6394 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z2940 57),(R Z7168 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z5045 u124 124),Z440,Z440⟩,⟨(R u96 Z1222 96),(R Z5795 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2171,Z6638,Z2171,Z2171⟩,⟨Z3320,Z7512,Z3320,Z3320⟩⟩,⟨⟨Z629,(R (R Z5325 u91 91) u124 124),Z629,Z629⟩,⟨Z1568,Z5968,Z1568,Z1568⟩,⟨(R (R Z2318 u46 46) u61 61),Z6815,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3594,(R Z7849 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4060,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z875 20),(R (R Z5507 u91 91) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1820,Z6220,Z1820,Z1820⟩,⟨Z2671,Z6978,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z305 7),Z4929,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1075 u117 117),(R (R Z5703 u117 117) u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),Z6448,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z7215,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z491,(R Z5214 u91 91),Z491,Z491⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5820 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2216,Z6713,Z2216,Z2216⟩,⟨Z3382,Z7585,Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z5393 u117 117),Z657,Z657⟩,⟨(R (R u96 Z1657 96) u128 128),Z6002,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u126 Z2394 126),Z6845,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4355 u91 91) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z916 u84 84),(R Z5558 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u104 Z1855 104),Z6280,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7067,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4967,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),(R Z5742 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2059 104),Z6504,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3031 57),(R Z7288 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z552 12),(R Z5266 u124 124),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1358,(R Z5840 u112 112),Z1358,Z1358⟩,⟨Z2240,Z6744,Z2240,Z2240⟩,⟨Z3454,(R Z7650 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z703 u94 94),(R Z5416 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,Z6048,Z1706,Z1706⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6883 u116 116),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3718⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4632,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z977 20),Z5578,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1897,(R Z6342 u116 116),Z1897,Z1897⟩,⟨Z2851,(R Z7105 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z368 71),Z5015,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R (R Z5772 u112 112) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),Z6572,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),Z7449,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z570 12),(R (R Z5294 u112 112) u117 117),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),(R (R Z5859 u117 117) u127 127),(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124)⟩,⟨(R u12 Z2257 12),Z6787,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3531,(R Z7768 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5463 u91 91) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,Z6108,Z1753,Z1753⟩,⟨Z2563,Z6900,Z2563,Z2563⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R (R Z5472 u91 91) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z6124,Z1758,Z1758⟩,⟨(R (R Z2585 u54 54) u58 58),Z6907,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4646 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z982 20),(R (R Z5583 u117 117) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1920 u117 117),Z6358,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2874 u117 117),(R Z7126 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5028 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5778 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z6594 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3230,(R Z7472 u116 116),Z3230,Z3230⟩⟩,⟨⟨Z605,(R Z5303 u117 117),Z605,Z605⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5866 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2262 12),Z6795,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3566,(R Z7801 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z5496 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z6172,Z1799,Z1799⟩,⟨Z2656,Z6947,Z2656,Z2656⟩⟩,⟨⟨Z288,(R (R Z4720 u117 117) u127 127),Z288,Z288⟩,⟨Z1047,(R Z5683 u117 117),Z1047,Z1047⟩,⟨Z1959,Z6408,Z1959,Z1959⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7188,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z472,(R Z5051 u117 117),Z472,Z472⟩,⟨Z1235,(R (R Z5801 u112 112) u127 127),Z1235,Z1235⟩,⟨Z2183,Z6660,Z2183,Z2183⟩,⟨Z3325,Z7554,Z3325,Z3325⟩⟩,⟨⟨Z638,(R Z5366 u112 112),Z638,Z638⟩,⟨Z1579,Z5978,Z1579,Z1579⟩,⟨Z2336,Z6825,Z2336,Z2336⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4197,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R Z5531 u127 127),Z897,Z897⟩,⟨Z1828,Z6236,Z1828,Z1828⟩,⟨Z2677,Z7024,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z320 71),Z4941,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5710 u112 112),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6464,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2964 121),Z7227,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z519,Z5227,Z519,Z519⟩,⟨Z1316,(R Z5828 u117 117),Z1316,Z1316⟩,⟨Z2223,Z6719,Z2223,Z2223⟩,⟨Z3390,Z7591,Z3390,Z3390⟩⟩,⟨⟨Z679,(R (R Z5401 u112 112) u124 124),Z679,Z679⟩,⟨(R u1 Z1672 1),Z6018,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2407,Z6856,Z2407,Z2407⟩,Z3674⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4406 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5565 u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1871,Z6300,Z1871,Z1871⟩,⟨(R u126 Z2815 126),Z7078,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4994,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R (R Z5752 u124 124) u127 127),Z1129,Z1129⟩,⟨(R u104 Z2075 104),Z6520,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u64 Z3077 64),Z7322,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5276 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1394,(R (R Z5846 u112 112) u127 127),Z1394,Z1394⟩,⟨Z2245,Z6753,Z2245,Z2245⟩,⟨Z3500,(R Z7685 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5427 u91 91) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,Z6060,Z1729,Z1729⟩,⟨Z2507,Z6888,Z2507,Z2507⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3820,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u12 Z771 12),(R (R Z5479 u91 91) u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1762,Z6132,Z1762,Z1762⟩,⟨(R Z2607 u116 116),Z6919,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4666 u112 112) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z986 20),Z5658,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,⟨Z2885,Z7149,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),(R Z5036 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5785 u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2131,Z6608,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7491,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z618,(R (R Z5309 u117 117) u127 127),Z618,Z618⟩,⟨(R Z1496 u94 94),(R (R (R Z5871 u117 117) u124 124) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6805,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨Z3572,(R Z7817 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5500 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z6188,Z1808,Z1808⟩,⟨(R Z2662 u116 116),Z6955,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z293,(R (R Z4732 u124 124) u127 127),Z293,Z293⟩,⟨Z1051,(R (R Z5691 u112 112) u124 124),Z1051,Z1051⟩,⟨(R u104 Z1965 104),Z6420,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2952 121),(R Z7200 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z484,(R Z5055 u127 127),Z484,Z484⟩,⟨(R u121 Z1268 121),(R Z5810 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,Z6692,Z2188,Z2188⟩,⟨Z3333,(R Z7566 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z647,Z5373,Z647,Z647⟩,⟨(R u96 Z1637 96),Z5988,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2346,Z6832,Z2346,Z2346⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4276,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z5543,Z909,Z909⟩,⟨Z1838,Z6250,Z1838,Z1838⟩,⟨(R u20 Z2682 20),Z7043,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4951 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R Z5723 u124 124),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6484,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,Z7253,Z3018,Z3018⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5234 u127 127),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R Z1336 u94 94),(R Z5832 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2230,Z6731,Z2230,Z2230⟩,⟨Z3434,Z7596,Z3434,Z3434⟩⟩,⟨⟨Z689,(R Z5406 u124 124),Z689,Z689⟩,⟨(R u65 Z1694 65),Z6028,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2425,(R Z6867 u116 116),Z2425,Z2425⟩,Z3707⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4420 u127 127),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R Z969 u91 91),(R Z5569 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1877,Z6312,Z1877,Z1877⟩,⟨Z2826,Z7084,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),(R Z5000 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5759 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z6528 u116 116),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R Z3095 u58 58),Z7407,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5284 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z5851 u112 112) u127 127),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2250,Z6764,Z2250,Z2250⟩,⟨Z3509,Z7737,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z720 7),(R Z5444 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,Z6076,Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z6892,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z787 96),(R (R Z5486 u91 91) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1773,Z6142,Z1773,Z1773⟩,⟨(R Z2612 u116 116),Z6928,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z247,(R (R Z4671 u112 112) u127 127),Z247,Z247⟩,⟨(R u20 Z990 20),Z5666,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6380,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u104 Z2920 104),Z7159,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5041 u112 112) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1210 96),(R Z5789 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6624 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7500,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z625,(R (R Z5320 u91 91) u112 112),Z625,Z625⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨Z2295,Z6811,Z2295,Z2295⟩,⟨Z3589,(R Z7832 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5504 u91 91) u117 117) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,Z6208,Z1816,Z1816⟩,⟨Z2667,Z6961,Z2667,Z2667⟩⟩,⟨⟨Z297,Z4926,Z297,Z297⟩,⟨(R Z1072 u117 117),(R Z5696 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,Z6440,Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z7211,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5206 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5815 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6708,Z2207,Z2207⟩,⟨Z3373,Z7578,Z3373,Z3373⟩⟩,⟨⟨Z652,(R Z5381 u127 127),Z652,Z652⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5996,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u126 Z2384 126),Z6841,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4313 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),Z5551,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1849 104),Z6264,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2735,Z7060,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4962 u91 91) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1115,(R (R Z5736 u112 112) u124 124),Z1115,Z1115⟩,⟨(R u71 Z2022 71),Z6498,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7261,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z549 12),(R Z5256 u124 124),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1346,(R (R Z5837 u124 124) u127 127),Z1346,Z1346⟩,⟨Z2237,Z6735,Z2237,Z2237⟩,⟨Z3445,(R Z7628 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z699 u94 94),(R Z5410 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),Z6036,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2449 u112 112),(R Z6879 u116 116),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3713⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4582 u124 124),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z974 20),(R Z5575 u124 124),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1893,Z6328,Z1893,Z1893⟩,⟨Z2839,Z7097,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z365 71),(R Z5010 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z5768 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z6554,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),(R Z7421 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z565 12),(R Z5291 u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u20 Z1409 20),(R Z5855 u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2254,Z6780,Z2254,Z2254⟩,⟨Z3522,(R Z7757 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5457 u91 91) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,(R Z6096 u116 116),Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6897,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5490 u91 91) u112 112) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,Z6158,Z1791,Z1791⟩,⟨Z2623,Z6938,Z2623,Z2623⟩⟩,⟨⟨Z269,(R (R Z4716 u117 117) u124 124),Z269,Z269⟩,⟨Z1032,(R Z5673 u112 112),Z1032,Z1032⟩,⟨(R u104 Z1953 104),(R Z6396 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z2941 57),(R Z7172 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5046 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u96 Z1223 96),(R Z5796 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2173,Z6644,Z2173,Z2173⟩,⟨Z3321,Z7518,Z3321,Z3321⟩⟩,⟨⟨Z631,(R (R Z5326 u91 91) u127 127),Z631,Z631⟩,⟨Z1569,Z5970,Z1569,Z1569⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6816 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3595,(R Z7851 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4062 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z877 20),(R (R (R Z5508 u91 91) u124 124) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1821,Z6224,Z1821,Z1821⟩,⟨(R u20 Z2673 20),Z6979,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4930 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z5704 u117 117) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6450,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z7216,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5215 u91 91) u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5821 u112 112) u124 124),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2217,Z6715,Z2217,Z2217⟩,⟨Z3384,(R Z7586 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z663,(R Z5395 u124 124),Z663,Z663⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6004,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2396 u112 112),(R Z6846 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4356 u91 91) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z5559 u112 112),Z917,Z917⟩,⟨(R u104 Z1857 104),Z6284,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2745 u61 61),Z7069,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4968,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1124 u94 94),(R Z5745 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2062 104),Z6506,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z3033 57),Z7294,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5267 u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1360,(R (R Z5841 u112 112) u124 124),Z1360,Z1360⟩,⟨Z2241,(R Z6746 u116 116),Z2241,Z2241⟩,⟨Z3455,(R Z7658 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5417 u124 124) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨(R Z2453 u127 127),Z6884,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4633 u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z978 20),(R Z5579 u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1898,(R Z6344 u116 116),Z1898,Z1898⟩,⟨Z2857,Z7108,Z2857,Z2857⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5018,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1161 71),(R (R Z5773 u112 112) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z6576,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7451 u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u12 Z571 12),(R (R Z5296 u112 112) u124 124),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1447,(R Z5860 u124 124),Z1447,Z1447⟩,⟨(R u12 Z2258 12),Z6789,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3534,(R Z7785 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5466 u91 91) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z6112,Z1754,Z1754⟩,⟨Z2564,Z6903,Z2564,Z2564⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R (R Z5474 u91 91) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,Z6126,Z1759,Z1759⟩,⟨(R (R Z2586 u54 54) u58 58),Z6913,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z983 20),(R Z5584 u124 124),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1921 u117 117),Z6360,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7133,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z5031,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5781 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z6596 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R Z7484 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z606,Z5304,Z606,Z606⟩,⟨Z1484,(R (R Z5868 u124 124) u127 127),Z1484,Z1484⟩,⟨Z2270,Z6796,Z2270,Z2270⟩,⟨Z3568,(R Z7806 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R Z5497 u91 91) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z6176,Z1802,Z1802⟩,⟨Z2658,Z6949,Z2658,Z2658⟩⟩,⟨⟨Z289,(R (R Z4729 u124 124) u127 127),Z289,Z289⟩,⟨Z1048,(R Z5685 u124 124),Z1048,Z1048⟩,⟨(R u104 Z1961 104),Z6410,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2949 121),Z7192,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z473,(R (R Z5052 u117 117) u124 124),Z473,Z473⟩,⟨(R u57 Z1239 57),(R Z5805 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,Z6664,Z2185,Z2185⟩,⟨Z3326,(R Z7555 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z641,Z5367,Z641,Z641⟩,⟨(R u96 Z1581 96),Z5980,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2342,(R Z6827 u116 116),Z2342,Z2342⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,Z5534,Z899,Z899⟩,⟨Z1832,Z6240,Z1832,Z1832⟩,⟨(R u20 Z2679 20),(R Z7032 u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4945 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5715 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6468,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7244,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z532,(R Z5228 u112 112),Z532,Z532⟩,⟨Z1317,Z5829,Z1317,Z1317⟩,⟨Z2224,Z6720,Z2224,Z2224⟩,⟨Z3425,Z7593,Z3425,Z3425⟩⟩,⟨⟨Z680,(R (R Z5402 u112 112) u127 127),Z680,Z680⟩,⟨(R u1 Z1675 1),Z6020,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2412,Z6859,Z2412,Z2412⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4408 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z5566 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,Z6304,Z1873,Z1873⟩,⟨(R u126 Z2816 126),(R Z7080 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4995 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5754 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u104 Z2077 104) u112 112),Z6522,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R u64 Z3088 64),Z7358,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u12 Z558 12),Z5277,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u20 Z1396 20),(R (R (R Z5848 u112 112) u117 117) u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u12 Z2246 12),Z6754,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3501,(R Z7695 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5429 u91 91) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,Z6066,Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6889,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z773,(R (R Z5480 u91 91) u127 127),Z773,Z773⟩,⟨Z1763,Z6134,Z1763,Z1763⟩,⟨(R Z2608 u116 116),Z6920,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4667 u112 112) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z987 20),(R Z5661 u124 124),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,⟨(R u64 Z2887 64),Z7151,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5038 u112 112) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,(R Z5786 u124 124),Z1177,Z1177⟩,⟨Z2151,Z6614,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7497,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z620,(R Z5310 u124 124),Z620,Z620⟩,⟨(R Z1497 u94 94),(R (R Z5872 u124 124) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6806,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3574,(R Z7821 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R Z5501 u91 91) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z6192,Z1813,Z1813⟩,⟨(R Z2663 u116 116),Z6956,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z294,Z4921,Z294,Z294⟩,⟨Z1054,(R (R Z5692 u112 112) u127 127),Z1054,Z1054⟩,⟨(R u104 Z1966 104),Z6424,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2953 121),Z7202,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z485,(R (R Z5056 u124 124) u127 127),Z485,Z485⟩,⟨(R u121 Z1270 121),(R (R Z5812 u117 117) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z6694 u116 116),Z2189,Z2189⟩,⟨Z3337,Z7568,Z3337,Z3337⟩⟩,⟨⟨Z649,(R Z5375 u112 112),Z649,Z649⟩,⟨(R u96 Z1638 96),Z5990,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2347,Z6835,Z2347,Z2347⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4306 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,Z5548,Z910,Z910⟩,⟨(R Z1844 u40 40),Z6252,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u20 Z2684 20),Z7049,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4952 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z5724 u127 127),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z6488 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z7254,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z5248,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R Z1337 u94 94),(R (R Z5833 u117 117) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2233,Z6732,Z2233,Z2233⟩,⟨Z3437,Z7601,Z3437,Z3437⟩⟩,⟨⟨Z691,(R Z5407 u127 127),Z691,Z691⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2427,Z6870,Z2427,Z2427⟩,Z3708⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4548 u124 124),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z971 20),(R (R Z5570 u112 112) u124 124),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1879,Z6316,Z1879,Z1879⟩,⟨Z2827,Z7085,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z362 71),(R Z5001 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5760 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6532,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7409 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z562 12),Z5287,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u20 Z1403 20),(R (R (R Z5852 u112 112) u124 124) u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u12 Z2251 12),Z6769,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3512,Z7750,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5447 u91 91) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z6080,Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6893,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z798 96),(R (R Z5487 u91 91) u127 127),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1787,Z6144,Z1787,Z1787⟩,⟨Z2613,Z6929,Z2613,Z2613⟩⟩,⟨⟨Z259,(R (R Z4672 u112 112) u127 127),Z259,Z259⟩,⟨(R u20 Z992 20),(R Z5670 u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6386,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7161 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5043 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,(R Z5792 u117 117),Z1212,Z1212⟩,⟨(R (R Z2162 u46 46) u58 58),Z6628,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,Z7508,Z3318,Z3318⟩⟩,⟨⟨Z626,(R Z5321 u91 91),Z626,Z626⟩,⟨Z1564,Z5960,Z1564,Z1564⟩,⟨Z2310,Z6812,Z2310,Z2310⟩,⟨Z3591,(R Z7838 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R (R (R Z5505 u91 91) u117 117) u127 127),Z859,Z859⟩,⟨Z1817,Z6212,Z1817,Z1817⟩,⟨Z2668,(R Z6969 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z298,Z4927,Z298,Z298⟩,⟨(R Z1073 u117 117),Z5699,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,(R Z6442 u116 116),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z7212,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z5207 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1288,(R (R Z5816 u124 124) u127 127),Z1288,Z1288⟩,⟨Z2212,(R Z6710 u116 116),Z2212,Z2212⟩,⟨Z3375,Z7581,Z3375,Z3375⟩⟩,⟨⟨Z653,(R Z5383 u112 112),Z653,Z653⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5998,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u126 Z2391 126),Z6842,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩⟩,⟨⟨⟨Z87,(R Z4316 u91 91),Z87,Z87⟩,⟨(R Z914 u84 84),(R Z5552 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1851 104),Z6268,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7061,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4964 u91 91) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,(R (R Z5737 u112 112) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z6500,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z7268,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5257 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1347,(R Z5838 u112 112),Z1347,Z1347⟩,⟨Z2238,Z6737,Z2238,Z2238⟩,⟨Z3446,(R Z7632 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5414 u117 117) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),Z6040,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6880,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4584 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z975 20),(R Z5576 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1894,Z6336,Z1894,Z1894⟩,⟨Z2842,Z7101,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z366 71),(R Z5011 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R (R Z5770 u112 112) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z6560,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z7442 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z566 12),(R Z5292 u112 112),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1410 12),(R Z5856 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2255 12),Z6782,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3524,Z7763,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z736 71),(R Z5459 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,Z6100,Z1750,Z1750⟩,⟨(R Z2556 u117 117),Z6898,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5492 u91 91) u112 112) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z6160,Z1793,Z1793⟩,⟨Z2632,Z6939,Z2632,Z2632⟩⟩,⟨⟨Z270,(R (R Z4717 u117 117) u127 127),Z270,Z270⟩,⟨Z1034,(R Z5678 u124 124),Z1034,Z1034⟩,⟨(R u104 Z1954 104),Z6400,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2945 57),Z7174,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5047 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1224,(R (R Z5798 u112 112) u117 117),Z1224,Z1224⟩,⟨Z2175,(R Z6646 u116 116),Z2175,Z2175⟩,⟨Z3322,(R Z7520 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z632,(R Z5333 u112 112),Z632,Z632⟩,⟨(R Z1574 u32 32),Z5972,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6817,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3596,(R Z7852 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4082,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z879 20),Z5524,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1822,(R Z6226 u116 116),Z1822,Z1822⟩,⟨Z2674,Z6988,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),Z4931,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R Z5705 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6452,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z7217,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R (R Z5218 u91 91) u117 117),Z493,Z493⟩,⟨(R Z1312 u58 58),(R (R Z5822 u112 112) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2220,Z6716,Z2220,Z2220⟩,⟨Z3385,Z7588,Z3385,Z3385⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5396 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,Z6008,Z1659,Z1659⟩,⟨Z2401,Z6847,Z2401,Z2401⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z922 20),Z5561,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1859,(R Z6288 u116 116),Z1859,Z1859⟩,⟨(R u126 Z2809 126),Z7072,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,Z4971,Z334,Z334⟩,⟨(R Z1126 u94 94),(R Z5746 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2068 104),Z6508,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z3034 57),Z7299,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z554 12),(R Z5270 u112 112),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1363,(R (R Z5842 u112 112) u127 127),Z1363,Z1363⟩,⟨Z2242,Z6749,Z2242,Z2242⟩,⟨Z3456,(R Z7665 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z5423 u91 91),Z705,Z705⟩,⟨Z1723,Z6052,Z1723,Z1723⟩,⟨(R u64 Z2460 64),Z6885,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4636 u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z979 20),(R Z5580 u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1899,Z6348,Z1899,Z1899⟩,⟨Z2858,Z7110,Z2858,Z2858⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5019 u124 124),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1163 71),Z5774,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6580,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3219 64),Z7452,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z572 12),(R (R Z5297 u112 112) u127 127),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1461,(R Z5861 u127 127),Z1461,Z1461⟩,⟨Z2259,(R Z6791 u116 116),Z2259,Z2259⟩,⟨Z3550,(R Z7792 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5469 u91 91) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z6116,Z1755,Z1755⟩,⟨Z2576,Z6904,Z2576,Z2576⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33058 ok33058)
