import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s38693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 6272640670563140157472) (lf 57349)) (node (lf 15369281669) (lf 963875879145439243) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 1116998268757737512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944727638820388896) (lf 9150611997831264501844) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1663115) (lf 3342667) (lf 1071975470918910040) (lf 1663115)) (node (lf 1062946280693858444) (lf 11543085096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 8412634126500250615852) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 909811796251590682) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 117661435084876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101206729) (lf 8486511180285328752694) (lf 15101206729) (lf 15101206729)) (node (lf 1958125) (lf 909835985507401798) (lf 1958125) (lf 1958125))) (node (node (lf 2080595991) (lf 1008892087766876188) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 9150422815860589019164) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332287348809) (lf 8412670166292385923136) (lf 53332287348809) (lf 53332287348809)) (node (lf 892989) (lf 7453376395475658784780) (lf 892989) (lf 892989)))) (node (node (node (lf 1335429) (lf 3326251) (lf 7010528450110397169700) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1117002667811340360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393151171) (lf 1035945568885194792) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859683) (lf 9127763988) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 3227993) (lf 8781650087062056714310) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 109962706092076) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 8486511174787770613804) (lf 130306155323533) (lf 130306155323533)) (node (lf 13355938164705535475786) (lf 792723703497883684) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10256632915856606773254) (lf 10469212167) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 136353804124246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 9150449853951027707962) (lf 1728659) (lf 1728659)) (node (lf 958563) (lf 738667307118788620) (lf 958563) (lf 958563))) (node (node (lf 1318945) (lf 819749693805658123) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 8265060165114212745244) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904298930389) (lf 9150620994035402981440) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 855771894291628052) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 972878685722574886) (lf 4630618117)) (node (lf 102816082649251) (lf 1117009264881107028) (lf 102816082649251) (lf 102816082649251)) (node (lf 119310502125765) (lf 8486322023603420708908) (lf 119310502125765) (lf 119310502125765)) (node (lf 13134604257418382426180) (lf 972854494453497868) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1695889) (lf 3506533) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 125356540198966) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7449731143) (lf 8486340043499488362550) (lf 7449731143) (lf 7449731143)) (node (lf 1071985919098699946) (lf 792727002032767018) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 87421711769747) (lf 12886007872) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276715) (lf 1008892084880736284) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232775721031) (lf 8265096210403906191418) (lf 52232775721031) (lf 52232775721031)) (node (lf 991349) (lf 6493947545257412608012) (lf 991349) (lf 991349))) (node (node (lf 864779649745649808) (lf 1116987273641295883) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 8486529180390187106332) (lf 13624729795) (lf 13624729795)) (node (lf 122059885199514) (lf 8412724213885960978504) (lf 122059885199514) (lf 122059885199514)) (node (lf 3162383) (lf 7674593214670058078230) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3178821) (lf 972878686393663536) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 1053968765702455398) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270217) (lf 7896071249239915102252) (lf 14564270217) (lf 14564270217)) (node (lf 13208400242012121219142) (lf 720658412878430230) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 116561118134336) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 8412616117599299239990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 111063023550538) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888187405) (lf 15435874315) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 7084369465202851627036) (lf 4362592315) (lf 4362592315)) (node (lf 122609976631495) (lf 9150639005135377612858) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 6272640659568023879692) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 963872580610506763) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 918834384642424872) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025162959) (lf 8486511192379956658252) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326231) (lf 6493992588950267789338) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 8781397864592202580000) (lf 155655)) (node (lf 30239724216359) (lf 1053947873035026443) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167501956) (lf 1026930672914726952) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 141302345490641) (lf 8634103164865969160278) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000833945388945089052676) (lf 3490125) (lf 7969876249829001691198) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 13422362664) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 7896161321232462676012) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040039) (lf 765699906710356000) (lf 2040039) (lf 2040039))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 128656551526476) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265082710607389065360) (lf 9150611981338590085174) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17248936145) (lf 1071965572093034566) (lf 17248936145) (lf 17248936145))) (node (node (lf 6375596055) (lf 102258474024971) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 7896071240443822080028) (lf 35738356162593) (lf 35738356162593)) (node (lf 66526963769429) (lf 8265105220901695832128) (lf 66526963769429) (lf 66526963769429)) (node (lf 2097388) (lf 8781623033578455236620) (lf 2097388) (lf 2097388)))) (node (node (node (lf 1335431) (lf 3457325) (lf 855785095276511268) (lf 1335431)) (node (lf 162730942472230) (lf 1008918475777507404) (lf 162730942472230) (lf 162730942472230)) (node (lf 8486430125394151096454) (lf 1053965465221333032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181492323) (lf 909831586185822270) (lf 7181492323) (lf 7181492323))) (node (node (lf 139275) (lf 3277151) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027697804) (lf 8634103141776224976940) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13355938164155175485482) (lf 972867688593031204) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 84023517546408279781031942) (lf 1105960) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 136354475212896) (lf 16711622839) (lf 16711622839)) (node (lf 51133264076869) (lf 8265042167208377647162) (lf 51133264076869) (lf 51133264076869)) (node (lf 974899) (lf 101164465160204) (lf 974899) (lf 974899))) (node (node (lf 53330676293661) (lf 900814492534374444) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231053472) (lf 9150503880653881835548) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1117015867454570708) (lf 8265060189303468556360) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260675) (lf 972865486348091412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 7010555475006696325162) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 1026943867054456839) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399367) (lf 7379535393577343860780) (lf 14027399367) (lf 14027399367)) (node (lf 13134604257418382180388) (lf 90169080578068) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1302663) (lf 3457383) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 105565599039546) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 7527136373262611120182) (lf 14966989007) (lf 14966989007)) (node (lf 7315742765) (lf 1071950178930245674) (lf 7315742765) (lf 7315742765))) (node (node (lf 10537361555) (lf 13422362635) (lf 10537361555) (lf 10537361555)) (node (lf 104466155454634) (lf 6715389547731715719196) (lf 104466155454634) (lf 104466155454634)) (node (lf 47834326425623) (lf 9150539925943575281722) (lf 47834326425623) (lf 47834326425623)) (node (lf 991351) (lf 7305604284502109274124) (lf 991351) (lf 991351))) (node (node (lf 1008911880453079184) (lf 900819990092513334) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 819749693805658152) (lf 15235375299) (lf 15235375299)) (node (lf 6241820749) (lf 9150611991234194735176) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 7010555464011580047382) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900799099506311300) (lf 3162439) (lf 8191327243009885143088) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 100066027552796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99740291179273090748661770) (lf 8633941012189639344172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504007367) (lf 101165137199126) (lf 15504007367) (lf 15504007367))) (node (node (lf 11879456909) (lf 3408249) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 126456722931776) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632368042000) (lf 8265060179407863906358) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7449960551) (lf 130854232850542) (lf 7449960551) (lf 7449960551))) (node (node (lf 85837127663781805736280076) (lf 15704612970) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 34638576148527) (lf 8264961085922410414108) (lf 34638576148527) (lf 34638576148527)) (node (lf 135804653068439) (lf 8265042170506912530496) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 7010528436916257636364) (lf 2039929) (lf 2039929))) (node (node (lf 15235113123) (lf 1026922976333217803) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 864793387331960872) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926440472734) (lf 8634103159368411021388) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277083) (lf 8191102050933888303130) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3326247) (lf 7453340377673756033056) (lf 548875)) (node (lf 88859811084653856798556166) (lf 954873077803057163) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 1008918473160097832) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709622460577) (lf 8486529217773582450784) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 95118293082253) (lf 3293521) (lf 7969930293024530235454) (lf 95118293082253)) (node (lf 7449468971) (lf 15033172008) (lf 7449468971) (lf 7449468971)) (node (lf 100344827939107644646129676) (lf 8634031084182186917932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1876169) (lf 891800696276959264) (lf 1876169) (lf 1876169))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 125358553464916) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 7379562422871689527354) (lf 14430150867) (lf 14430150867)) (node (lf 1941681) (lf 999913475613114448) (lf 1941681) (lf 1941681))) (node (node (lf 12819112095) (lf 116553870016523) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 8633941003393546321948) (lf 106115691389105) (lf 106115691389105)) (node (lf 12691900407449987481672) (lf 9150548936441364922432) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 210014640521278) (lf 855768595756695572) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1597579) (lf 3244337) (lf 828755801064947750) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1053954470104891399) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 1117021358502264872) (lf 1646665) (lf 1646665)) (node (lf 15369789603) (lf 747674513084563468) (lf 15369789603) (lf 15369789603))) (node (node (lf 253963) (lf 3408225) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 136350985551916) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465227) (lf 9150638997438796218412) (lf 5436465227) (lf 5436465227)) (node (lf 131407411962059) (lf 855775197792813094) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 963857191810515078) (lf 11543085067) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064422427) (lf 136354877866086) (lf 33539064422427) (lf 33539064422427)) (node (lf 102762974726248130400518164) (lf 7822338323837052616762) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13651122103079349665842) (lf 909804095509004300) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 87046201075363972919820304) (lf 954857684640038923) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 8634031075386093895708) (lf 5033730115) (lf 5033730115)) (node (lf 14967005387) (lf 8265096218100487585864) (lf 14967005387) (lf 14967005387)) (node (lf 3547567) (lf 1071947978161569812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8781505956480817807402) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 1053965467167572064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512009) (lf 8264979109117012951084) (lf 13490512009) (lf 13490512009)) (node (lf 15906676933) (lf 107761266884628) (lf 15906676933) (lf 15906676933))) (node (node (lf 1695903) (lf 3441003) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 8412580088802280210486) (lf 16040714443) (lf 16040714443)) (node (lf 13429720636300764741676) (lf 909823890879496240) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12550660251) (lf 14228185172) (lf 12550660251) (lf 12550660251)) (node (lf 4362575931) (lf 7527046286976412385308) (lf 4362575931) (lf 4362575931)) (node (lf 103367511432038939215151126) (lf 8412724206189379584058) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 828750301761896460) (lf 974951) (lf 974951))) (node (node (lf 2885984291) (lf 1008906378532012043) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 918828887084204072) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338135) (lf 7896161338824648720460) (lf 6510338135) (lf 6510338135)) (node (lf 3227925) (lf 6272613645666841002010) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138699) (lf 3293511) (lf 972881985465417790) (lf 1138699)) (node (lf 130303739125925) (lf 112160655638556) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206509478091) (lf 7896107278036934131756) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911015) (lf 972859992011636758) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940553) (lf 3506553) (lf 14026940553) (lf 14026940553)) (node (lf 1458340) (lf 116561655005256) (lf 1458340) (lf 1458340)) (node (lf 123709085573321) (lf 8412670160794827784246) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503516619794991923246) (lf 972881982244192318) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 87971467575436) (lf 774704900767711243) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691405487) (lf 7379535384781250838556) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076798002144061571222) (lf 7896125303430559924288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716307144792) (lf 7010555458514021908492) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10773096719422698307588) (lf 1053944576715079738) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377215173) (lf 1008908577555300392) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690018385) (lf 8265105231896812109908) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391773) (lf 7969759136447480545306) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 7969885240535582031904) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1008916276754251848) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768226848774) (lf 1008922871206674472) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976446263456) (lf 9150639026026098540640) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 112710479093893) (lf 3490133) (lf 8781623064364780814404) (lf 112710479093893)) (node (lf 11879702699) (lf 16643981352) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 8486466138791496826924) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 999887087334047776) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046450943836164) (lf 100064618266635) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322647) (lf 123159664394326) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761491) (lf 8265006138411358617658) (lf 1761491) (lf 1761491)) (node (lf 1712305) (lf 1071978766232567902) (lf 1712305) (lf 1712305))) (node (node (lf 14966579355) (lf 125351036780555) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744801) (lf 8265042150715703230492) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622509769) (lf 9150593972437638709312) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105569) (lf 972862187813158932) (lf 2105569) (lf 2105569)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 882806693175001126) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 1008922873824018516) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852101) (lf 7527091331768779194412) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772442819) (lf 882782501905924108) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187979) (lf 3375461) (lf 1187979) (lf 1187979)) (node (lf 35737416572945) (lf 112162400469046) (lf 35737416572945) (lf 35737416572945)) (node (lf 5302214727) (lf 7822257256844736544822) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458690250) (lf 936839991085629478) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (node (lf 11584834534455804051482) (lf 837755296490520604) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 118761551708356) (lf 8486421110491804434490) (lf 118761551708356) (lf 118761551708356)) (node (lf 1859795) (lf 1071933684510261260) (lf 1859795) (lf 1859795))) (node (node (lf 106113677893777) (lf 1026915279751708683) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 8412724189696705167388) (lf 13356277955) (lf 13356277955)) (node (lf 14899888330) (lf 9150539933640156676168) (lf 14899888330) (lf 14899888330)) (node (lf 3244301) (lf 6272586621870053474326) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3473729) (lf 7969903260431649685546) (lf 319495)) (node (lf 26941055131661) (lf 1035953267949748324) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 9150422824656682041388) (lf 13490495625) (lf 13490495625)) (node (lf 1892455) (lf 118756383326228) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3285391) (lf 2214731789) (lf 2214731789)) (node (lf 1499315) (lf 128655343566906) (lf 1499315) (lf 1499315)) (node (lf 1712209) (lf 7527172402059630149686) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 1071953477465129008) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143888236565) (lf 15033171979) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575901) (lf 8486276978811053899804) (lf 4362575901) (lf 4362575901)) (node (lf 135804653084887) (lf 8486529196882861523002) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 7674566187574735667212) (lf 7986798647) (lf 7986798647))) (node (node (lf 11208532131) (lf 918836583665713159) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1116987273641295912) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393488019486) (lf 8634031101774372962380) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211543) (lf 7305631313796454940698) (lf 3211543) (lf 3211543)))) (node (node (node (lf 614411) (lf 3162443) (lf 999907981276201030) (lf 614411)) (node (lf 792728653582860428) (lf 125354795368476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198019) (lf 9150485875051465343020) (lf 13893198019) (lf 13893198019)) (node (lf 131407143526599) (lf 747682209665957914) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 126457259802696) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912724066449) (lf 8412679167994082541622) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040911055) (lf 936856483760046148) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214846491) (lf 918820090991050763) (lf 2214846491) (lf 2214846491)) (node (lf 7084410014100092207262) (lf 8264979100320919928860) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1777753) (lf 8633995066380284166208) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 936849886958714892) (lf 16711884985) (lf 16711884985))) (node (node (lf 15369281699) (lf 918839886428602432) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 954868679756480552) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 8634085149367948017748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 7453340374375221149722) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 828753601639006240) (lf 90117)) (node (lf 1026915284114751620) (lf 1008911878707740736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 918844280247222312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179345) (lf 8634112170965712289876) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 3375437) (lf 1071978769453793374) (lf 1155085)) (node (lf 1433647) (lf 12214255656) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 8486421102795223040044) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 1071941382837223450) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503480342) (lf 123158993305676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085524113) (lf 8634085132875273601078) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105583) (lf 936857583271673926) (lf 2105583) (lf 2105583))) (node (node (lf 4228112411) (lf 1026906483658555403) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 7379562406379015110684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66526963769431) (lf 8486457142587358347328) (lf 66526963769431) (lf 66526963769431)) (node (lf 761917) (lf 7674737324360576057356) (lf 761917) (lf 761917)))) (node (node (node (lf 1597573) (lf 3375405) (lf 7969759141945038684196) (lf 1597573)) (node (lf 26940786663461) (lf 954875280517398604) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044291) (lf 1117010363385823272) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913040483) (lf 87970057986080) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 3277145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 112161729380396) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 8634085127377715462188) (lf 130305886822541) (lf 130305886822541)) (node (lf 13355938164705535475754) (lf 101166076723236) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10256777031044682629126) (lf 10470088732) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 125359358771296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 7527172404258653405242) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 747674506507747340) (lf 958515) (lf 958515))) (node (node (lf 35736342749213) (lf 837764092583575559) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194036617376) (lf 8412634117704157593628) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904298930377) (lf 9150639008433912496192) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 882793492458504212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 999900283486847014) (lf 2483200005)) (node (lf 129204361715875) (lf 1008923973335646294) (lf 129204361715875) (lf 129204361715875)) (node (lf 13490512069) (lf 8633895976193365557292) (lf 13490512069) (lf 13490512069)) (node (lf 13134604257418382426148) (lf 82472499068948) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1302667) (lf 3539301) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 126456051843126) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 8633913996089433210934) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 101166479376426) (lf 1941613) (lf 1941613))) (node (node (lf 102815008792731) (lf 12885426187) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 1026906483658653724) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232775720983) (lf 8412670162993851039802) (lf 52232775720983) (lf 52232775720983)) (node (lf 958565) (lf 828747003226963980) (lf 958565) (lf 958565))) (node (node (lf 1008894837821505680) (lf 837769590141796363) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 8634103132980131954716) (lf 14161600707) (lf 14161600707)) (node (lf 6510321749) (lf 8486511190180933402696) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 8191102048734865047574) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3195205) (lf 7305766433879904206896) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 1117021358502264843) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7969930299079227113608) (lf 8265006130714777223212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13208400242012121219110) (lf 738672811387944982) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 117660629778496) (lf 12282388643) (lf 12282388643)) (node (lf 12396576851988690042896) (lf 8633977046484216512566) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906676909) (lf 114361558433872) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537319477269) (lf 15704342535) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592311) (lf 7379517370382741323804) (lf 4362592311) (lf 4362592311)) (node (lf 118211661586583) (lf 7527172407557188288576) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 828753600296828940) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013854883) (lf 963872584167505978) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 954863182198259752) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025162911) (lf 8634085144969901506636) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162395) (lf 6272640667264605274138) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 7010528447911373914144) (lf 548871)) (node (lf 56628003282983) (lf 1116998268757737483) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 1053952271081603112) (lf 1630279) (lf 1630279)) (node (lf 123710025113761) (lf 9150611998930776129622) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 8781532989073698357310) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 13690830888) (lf 7449485359) (lf 7449485359)) (node (lf 51132458639373) (lf 8265096202707324796972) (lf 51132458639373) (lf 51132458639373)) (node (lf 1892553) (lf 792721504474628128) (lf 1892553) (lf 1892553))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 136353133035596) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728595) (lf 8634112154473037873206) (lf 1728595) (lf 1728595)) (node (lf 17248936113) (lf 936859782294929482) (lf 17248936113) (lf 17248936113))) (node (node (lf 6375858207) (lf 109960223064104) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047702576) (lf 8265006121918684200988) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66526426865737) (lf 8412679173491640680512) (lf 66526426865737) (lf 66526426865737)) (node (lf 7449862207) (lf 936831191234035732) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1597575) (lf 3522861) (lf 7969849213937586257956) (lf 1597575)) (node (lf 162730942472228) (lf 1008918473160097803) (lf 162730942472228) (lf 162730942472228)) (node (lf 8486466154191170060422) (lf 1117015860944044072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504023779) (lf 76974940913676) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 3318163) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 125355869110316) (lf 16040583343) (lf 16040583343)) (node (lf 1062962225558880396) (lf 9150611975841031946284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407546245323) (lf 765703205245239334) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 100615985488019) (lf 327691) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 126459138850916) (lf 16711688377) (lf 16711688377)) (node (lf 48933972254741) (lf 8412616119798322495546) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 855760899175251980) (lf 811091) (lf 811091))) (node (node (lf 53330676293649) (lf 900814488306286603) (lf 53330676293649) (lf 53330676293649)) (node (lf 1153027619828400288) (lf 8265096193911231774748) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117012018962530504) (lf 8486421118188385828936) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3318163) (lf 101166210138132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3244351) (lf 7969786166841337839658) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1026943869403299936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 7527109346167288709164) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369789637) (lf 91268592222228) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433735) (lf 3539303) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 109963645616186) (lf 12953460881) (lf 12953460881)) (node (lf 16040730831) (lf 7822284278442500816950) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 101166882029616) (lf 7315693645) (lf 7315693645))) (node (node (lf 12550643867) (lf 13422911560) (lf 12550643867) (lf 12550643867)) (node (lf 104466155454618) (lf 6862963500321660567580) (lf 104466155454618) (lf 104466155454618)) (node (lf 52232641372183) (lf 8412679170193105797178) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 7674539165976971395084) (lf 8121147495) (lf 8121147495))) (node (node (lf 1008911880453062800) (lf 954863182198259723) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8338874188302428700867) (lf 837764092583575592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241820701) (lf 8634112164368642523208) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 855785094336987158) (lf 3326223) (lf 3326223)))) (node (node (node (lf 109960357789828) (lf 3211591) (lf 8781623053369664536624) (lf 109960357789828)) (node (lf 97318390292645) (lf 102265050841116) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175328513094859710474) (lf 9150449846254446313516) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15504007335) (lf 882787999464062998) (lf 15504007335) (lf 15504007335))) (node (node (lf 14026940557) (lf 3424633) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 128655746220096) (lf 12416606373) (lf 12416606373)) (node (lf 114912858317001) (lf 8412634131997808754742) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449960495) (lf 882809989696618558) (lf 7449960495) (lf 7449960495))) (node (node (lf 88521223397517) (lf 16644104312) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341815) (lf 8412535038512355262492) (lf 4228341815) (lf 4228341815)) (node (lf 135804116066455) (lf 8633977051981774651456) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264583256) (lf 7305676342096147333132) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8338730055520019054755) (lf 1026922978950807610) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 900822184887795752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 9150611993433217990732) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 828755800259641370) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286739) (lf 3408169) (lf 7674701306558673305632) (lf 286739)) (node (lf 88859811120685952419553286) (lf 963880277192015879) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687899719) (lf 1026932871938015272) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345441441) (lf 8634103170363527299168) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 112710479126669) (lf 3342673) (lf 8191291221909447508030) (lf 112710479126669)) (node (lf 4228243495) (lf 15301640232) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114897932) (lf 9150539918246993887276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16711983305) (lf 909815094786474016) (lf 16711983305) (lf 16711983305))) (node (node (lf 945853788618670227) (lf 3539327) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015642841239) (lf 126458065109076) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745107) (lf 7527136375461634375738) (lf 1745107) (lf 1745107)) (node (lf 15906513073) (lf 1071971069651173456) (lf 15906513073) (lf 15906513073))) (node (node (lf 14966595743) (lf 123151745089543) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 9150449837458353291292) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622509781) (lf 8412724209487914467392) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105593) (lf 882790193923571732) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1335443) (lf 3309873) (lf 828759099599880230) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1053954470104891403) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 6863008545114027376684) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772475619) (lf 765688911594078220) (lf 15772475619) (lf 15772475619))) (node (node (lf 385035) (lf 3440993) (lf 385035) (lf 385035)) (node (lf 35737416622121) (lf 102266795671606) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 7084387493895012302902) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962027) (lf 882796795557085222) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 963870385950048390) (lf 11543863340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 136355146301546) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311307530437) (lf 7896125300132025040954) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 936825693675880460) (lf 2023651) (lf 2023651))) (node (node (lf 10625756967207516225552) (lf 1008900880973791239) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 9150539909450900865052) (lf 5033746499) (lf 5033746499)) (node (lf 14967005339) (lf 8412670170690432434248) (lf 14967005339) (lf 14967005339)) (node (lf 3383707) (lf 909831583300042772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 7969876238833885413418) (lf 13221798021)) (node (lf 1417261) (lf 1053965465221333003) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 8412553061706957799468) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 108860778528788) (lf 15906676901) (lf 15906676901))) (node (node (lf 1695919) (lf 3457387) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 123157785346106) (lf 3691405331) (lf 3691405331)) (node (lf 14966972615) (lf 8486367065097252634678) (lf 14966972615) (lf 14966972615)) (node (lf 1941739) (lf 936845488643768368) (lf 1941739) (lf 1941739))) (node (node (lf 12550627475) (lf 14362001415) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 7822194192156302082076) (lf 4094124077) (lf 4094124077)) (node (lf 103367511405016791359471638) (lf 8486511182484352008250) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974935) (lf 7010483400919983849484) (lf 974935) (lf 974935))) (node (node (lf 2886000675) (lf 1026920777309929479) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 954857684640038952) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338127) (lf 8265096220299510841420) (lf 6510338127) (lf 6510338127)) (node (lf 3277077) (lf 828750302701420570) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106507) (lf 3342663) (lf 909834889216999492) (lf 106507)) (node (lf 130303739125901) (lf 116558702215196) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980291) (lf 8265042159511796252716) (lf 13758980291) (lf 13758980291)) (node (lf 16577781959) (lf 999881589775908886) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879587985) (lf 3539321) (lf 11879587985) (lf 11879587985)) (node (lf 1507492) (lf 117661166649416) (lf 1507492) (lf 1507492)) (node (lf 15101206735) (lf 8486457137089800208438) (lf 15101206735) (lf 15101206735)) (node (lf 16040943847) (lf 999903580008464446) (lf 16040943847) (lf 16040943847))) (node (node (lf 10537353356) (lf 774704907143184412) (lf 10537353356) (lf 10537353356)) (node (lf 106115691405471) (lf 7527109337371195686940) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076770979996205891734) (lf 8265060184905422045248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130777) (lf 7969786150348663422988) (lf 16712130777) (lf 16712130777))) (node (node (lf 88255274378863047984037892) (lf 1116994970222805003) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 1026922976333217832) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690018337) (lf 9150548947436481200212) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473693) (lf 8191120065332397817882) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 8191327234213792120864) (lf 1106053)) (node (lf 1035923583015338118) (lf 1035937874518523976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768159698950) (lf 1026937269984591912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564909216) (lf 8634112179761805312100) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 112711552835717) (lf 3359063) (lf 8191291226307494019142) (lf 112711552835717)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 8634040091381441675308) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030211084331) (lf 1071944681372106784) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1243039678052057092) (lf 112159246352395) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 125358687682646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134467) (lf 8412580091001303466042) (lf 14430134467) (lf 14430134467)) (node (lf 17248690353) (lf 675616911396077580) (lf 17248690353) (lf 17248690353))) (node (node (lf 12819095703) (lf 128649974317067) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 8412616103305648078876) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904298930391) (lf 8486529200181396406336) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105537) (lf 747685501624123412) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1089541) (lf 3424567) (lf 891813892429758502) (lf 1089541)) (node (lf 102815948431523) (lf 1008922874092453972) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101460473106039095364) (lf 7822239236948668891180) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15772442787) (lf 891789701160681484) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187975) (lf 3391845) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 116560447045686) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6375989323) (lf 7896044233139708969014) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458690218) (lf 972868788104658982) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 85231410240267290920763402) (lf 12482723851) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834534455803985946) (lf 864776894657396764) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14295908548) (lf 8633995063081749282874) (lf 14295908548) (lf 14295908548)) (node (lf 1859763) (lf 6272568601973985820684) (lf 1859763) (lf 1859763))) (node (node (lf 123705863938193) (lf 1026915282369413164) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 8486511165991677591580) (lf 13624713411) (lf 13624713411)) (node (lf 14899888282) (lf 8265105225299742343240) (lf 14899888282) (lf 14899888282)) (node (lf 3260685) (lf 7010456384819777716246) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3506497) (lf 8781587021274110623786) (lf 581639)) (node (lf 59926672416811) (lf 1053967664244621323) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564335817) (lf 7379562415175108132908) (lf 14564335817) (lf 14564335817)) (node (lf 56631493189671) (lf 122054918258708) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473613) (lf 3309935) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 136351925076026) (lf 1532083) (lf 1532083)) (node (lf 53331750412361) (lf 7822320307239519846454) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941733) (lf 104465953783870) (lf 1941733) (lf 1941733))) (node (node (lf 18143888236557) (lf 15301927012) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009373) (lf 8633850931400998748188) (lf 4094009373) (lf 4094009373)) (node (lf 122610110881943) (lf 8634103149472806371386) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 7969714092754625363980) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476967587) (lf 918836583665713163) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 837769590141796392) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321431) (lf 9150539935839179931724) (lf 15101321431) (lf 15101321431)) (node (lf 3227927) (lf 7674566195271317061658) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155211) (lf 3195211) (lf 936859785516154954) (lf 1155211)) (node (lf 1062946280693907620) (lf 126454307012636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772278987) (lf 7822338316140471222316) (lf 15772278987) (lf 15772278987)) (node (lf 131407143526567) (lf 765696608175472666) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 128656283091016) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 8634040096878999814198) (lf 15101206733) (lf 15101206733)) (node (lf 131407411994831) (lf 972885280779075652) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214846487) (lf 918820095219302428) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299327662) (lf 8412553052910864777244) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332287348821) (lf 9150503900445091135552) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315055288) (lf 7453340366678639755276) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11611185285) (lf 954868679756480519) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311429) (lf 1008911876090232872) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517712) (lf 9150593983432754987092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211553) (lf 8781505947684724785178) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 7305658338692754096160) (lf 155653)) (node (lf 1368103) (lf 1008911876090232843) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 954873077803057192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490649) (lf 9150639019429028773972) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 42334217805837) (lf 3391821) (lf 7305793463174249873470) (lf 42334217805837)) (node (lf 3288719403) (lf 12482723880) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 8633995055385167888428) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892581) (lf 738678308946083872) (lf 1892581) (lf 1892581))) (node (node (lf 5570224147) (lf 3539325) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 125358016593996) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027399313) (lf 9150593966940080570422) (lf 14027399313) (lf 14027399313)) (node (lf 1958097) (lf 972886380290703430) (lf 1958097) (lf 1958097))) (node (node (lf 6375596059) (lf 1053928081825431563) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 7527136358968959959068) (lf 1581121) (lf 1581121)) (node (lf 66526426882121) (lf 8634031095177303195712) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711431637323710524) (lf 8781559983183671934988) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1138823) (lf 3391789) (lf 7010555471708161441828) (lf 1138823)) (node (lf 1333091880732508196) (lf 963882479503720524) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 127008023109831) (lf 1026943867054456872) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181475939) (lf 76973665845260) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046286980976582794) (lf 3162463) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 116559775957036) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027697860) (lf 9150593961442522431532) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13355938164705535279146) (lf 882795696045457444) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10256777044238822162438) (lf 10469212171) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 126458870415456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995625029) (lf 7822320309438543102010) (lf 51132995625029) (lf 51132995625029)) (node (lf 974947) (lf 765688905285664780) (lf 974947) (lf 974947))) (node (node (lf 53328528793629) (lf 837764092583575563) (lf 53328528793629) (lf 53328528793629)) (node (lf 1153027620231119024) (lf 8486421093999130017820) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9150593986187843240136) (lf 7822338331533634011208) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3219847) (lf 891800691847462932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 1071957877524906022) (lf 4630683653)) (node (lf 129205167055019) (lf 1053959967663112203) (lf 129205167055019) (lf 129205167055019)) (node (lf 110514274869385) (lf 9150404810258172526636) (lf 110514274869385) (lf 110514274869385)) (node (lf 13134604253569890156580) (lf 84671522357268) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1433739) (lf 3408231) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 128655075131446) (lf 12953460911) (lf 12953460911)) (node (lf 14027448523) (lf 9150422830154240180278) (lf 14027448523) (lf 14027448523)) (node (lf 7315742821) (lf 891806193835098154) (lf 7315742821) (lf 7315742821))) (node (node (lf 10671595675) (lf 13422362631) (lf 10671595675) (lf 10671595675)) (node (lf 105015911211163) (lf 1035913683047612444) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106488855) (lf 8486457139288823463994) (lf 48934106488855) (lf 48934106488855)) (node (lf 958549) (lf 7010456379322219577356) (lf 958549) (lf 958549))) (node (node (lf 1008911880453079196) (lf 837769595577647158) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235342531) (lf 8634112140179386712092) (lf 15235342531) (lf 15235342531)) (node (lf 6510321741) (lf 9150593976835685220424) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 7453250300183650320406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79174032212100) (lf 3227973) (lf 7969849220534656024624) (lf 79174032212100)) (node (lf 90673421238059478307651596) (lf 10469310492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 8412580083304722071596) (lf 1663051) (lf 1663051)) (node (lf 13208400238163494748198) (lf 747680010642702358) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9731940489) (lf 3252619) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 123158187999296) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292496) (lf 9150485880549023481910) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906480301) (lf 118759604944984) (lf 15906480301) (lf 15906480301))) (node (node (lf 51129505521677) (lf 15704580202) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592303) (lf 7527091322972686172188) (lf 4362592303) (lf 4362592303)) (node (lf 135804653068487) (lf 7822320312737077985344) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 7453232280287582666764) (lf 16577650871) (lf 16577650871))) (node (node (lf 15235080355) (lf 1008908580172857402) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1008906378532012072) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 9150593979034708475980) (lf 14967038159) (lf 14967038159)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 7453250305681208459296) (lf 155659)) (node (lf 56628540153895) (lf 918844280247222283) (lf 56628540153895) (lf 56628540153895)) (node (lf 47833655337027) (lf 1117002666804314152) (lf 47833655337027) (lf 47833655337027)) (node (lf 141302345490593) (lf 8634112172065223917654) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 81000834017453136398098442) (lf 3211601) (lf 7674737351848366751806) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 14227767336) (lf 3154468903) (lf 3154468903)) (node (lf 59928551661581) (lf 8412670155297269645356) (lf 59928551661581) (lf 59928551661581)) (node (lf 16711999689) (lf 101165808287776) (lf 16711999689) (lf 16711999689))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 117661971955796) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 9150620988537844842550) (lf 5839167571) (lf 5839167571)) (node (lf 16040730801) (lf 972888579313958986) (lf 16040730801) (lf 16040730801))) (node (node (lf 10805829787) (lf 109955994943499) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047702560) (lf 8412580074508629049372) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 66526963769417) (lf 8486466149786613104704) (lf 66526963769417) (lf 66526963769417)) (node (lf 210014640652382) (lf 765696601867108372) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1204363) (lf 3178801) (lf 8191327236412815376420) (lf 1204363)) (node (lf 1400875) (lf 1026932871938015243) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093574) (lf 1035953265466703912) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772459235) (lf 675616919046504460) (lf 15772459235) (lf 15772459235))) (node (node (lf 385041) (lf 3342687) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 126455380754476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027648652) (lf 8634112148975479734316) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 130307900334251) (lf 792724803009511462) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 118209782145171) (lf 1138728) (lf 118209782145171) (lf 118209782145171)) (node (lf 136352328261814) (lf 128658162139236) (lf 136352328261814) (lf 136352328261814)) (node (lf 102762974726248130400632900) (lf 8633977048683239768122) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 882782497342128140) (lf 811059) (lf 811059))) (node (node (lf 10625612834976808796176) (lf 918828891043889196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1597507) (lf 8412670146501176623132) (lf 1597507) (lf 1597507)) (node (lf 1117015867454570696) (lf 8633995070778330677320) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3350935) (lf 936839987327189012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 7674701312056231444522) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 1026943869671735392) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564270279) (lf 7822257251347178405932) (lf 14564270279) (lf 14564270279)) (node (lf 15369789605) (lf 96766150443028) (lf 15369789605) (lf 15369789605))) (node (node (lf 1695879) (lf 3359083) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 112162668904506) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13893198023) (lf 7896071254737473241142) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 882802293115224112) (lf 7315693613) (lf 7315693613))) (node (node (lf 102815008776339) (lf 13691314252) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466155389082) (lf 7084324429206577840156) (lf 104466155389082) (lf 104466155389082)) (node (lf 65426780905495) (lf 8634040099078023069754) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 1335331) (lf 963870381587218443) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 864785690750451752) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 9150620998433449492552) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 7305766419586253045782) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109960827576454) (lf 3227975) (lf 882809992917844030) (lf 109960827576454)) (node (lf 97318390292621) (lf 105563585773596) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175328513094792527882) (lf 7527172396562072010796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577847527) (lf 891795198718820374) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805715081) (lf 3449251) (lf 10805715081) (lf 10805715081)) (node (lf 12349489316) (lf 136352327729216) (lf 12349489316) (lf 12349489316)) (node (lf 123709085573325) (lf 8633995060882726027318) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 891817188951375934) (lf 7449927759) (lf 7449927759))) (node (node (lf 87971467575436) (lf 16643981323) (lf 87971467575436) (lf 87971467575436)) (node (lf 96111964126363120197550110) (lf 8486322014807327686684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076798002144061571270) (lf 9150485886046581620800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716307161204) (lf 7453250294686092181516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1351717) (lf 1035930177937129530) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 918836583665713192) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051161) (lf 8634112166567665778764) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326235) (lf 7010528444612839030810) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3424553) (lf 7969849211738563002400) (lf 548883)) (node (lf 88859811120685952352403462) (lf 963880280480464968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 1035940071326973992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141302345375905) (lf 9150612004428334268512) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112711552868493) (lf 3375445) (lf 8191327250706466537534) (lf 112711552868493)) (node (lf 7449468967) (lf 15435874344) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 8265105209906579554348) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040009) (lf 936836692550746144) (lf 2040009) (lf 2040009))) (node (node (lf 46731190509587) (lf 1105931) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642742935) (lf 128657088397396) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916739) (lf 7822284280641524072506) (lf 14295916739) (lf 14295916739)) (node (lf 2105553) (lf 999917873659625560) (lf 2105553) (lf 2105553))) (node (node (lf 10671579287) (lf 123154362794024) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 7527172387765978988572) (lf 141300197744825) (lf 141300197744825)) (node (lf 119311441764553) (lf 8486511185782886891584) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249018081) (lf 891797393312530452) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3326257) (lf 8781442903887011250214) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1117004865827602443) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964805) (lf 7084369473998944649260) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007363) (lf 792710509358350348) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 3490145) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 105565330604086) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 7379535399074901999670) (lf 6376005711) (lf 6376005711)) (node (lf 131407411765419) (lf 891803994811842598) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 963870386419851398) (lf 12214919222) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 32439015923739) (lf 774704900767809564) (lf 32439015923739) (lf 32439015923739)) (node (lf 118761551708356) (lf 8265060181606887161914) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023635) (lf 972854491231715340) (lf 2023635) (lf 2023635))) (node (node (lf 106113677910173) (lf 1008900883591462956) (lf 106113677910173) (lf 106113677910173)) (node (lf 5570617411) (lf 8412679153700431380508) (lf 5570617411) (lf 5570617411)) (node (lf 14966939803) (lf 8486457146985404858440) (lf 14966939803) (lf 14966939803)) (node (lf 3178765) (lf 936859778536783892) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3408193) (lf 7453376411968333201450) (lf 1105927)) (node (lf 26941055131685) (lf 1117015861950873696) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270277) (lf 8486340038001930223660) (lf 14564270277) (lf 14564270277)) (node (lf 15369543845) (lf 111059801817108) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574581133446) (lf 3539307) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840803) (lf 125356808634426) (lf 3959840803) (lf 3959840803)) (node (lf 16040714439) (lf 8633941017687197483062) (lf 16040714439) (lf 16040714439)) (node (lf 15906726117) (lf 972874285662797872) (lf 15906726117) (lf 15906726117))) (node (node (lf 6862900449933387776138) (lf 14362402902) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124061) (lf 8264916049926136627228) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 8634085135074296856634) (lf 119311441748167) (lf 119311441748167)) (node (lf 974903) (lf 7231844329804901122060) (lf 974903) (lf 974903))) (node (node (lf 3422871587) (lf 1035927978913873974) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 1008900880973791272) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338079) (lf 8412670172889455689804) (lf 6510338079) (lf 6510338079)) (node (lf 3326229) (lf 7010483408616565243930) (lf 3326229) (lf 3326229)))) (node (node (node (lf 221195) (lf 3457353) (lf 936856486981271620) (lf 221195)) (node (lf 97318390243469) (lf 117658213859356) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206375243971) (lf 8412616112101741101100) (lf 129206375243971) (lf 129206375243971)) (node (lf 16577781927) (lf 1071939183813967894) (lf 16577781927) (lf 16577781927))) (node (node (lf 14027071633) (lf 3187075) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 9150539923744552026166) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943823) (lf 891820487486259268) (lf 16040943823) (lf 16040943823))) (node (node (lf 10738704524) (lf 819740903416971292) (lf 10738704524) (lf 10738704524)) (node (lf 105015911309487) (lf 7822257242551085383708) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076798002144061472918) (lf 8412634137495366893632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130745) (lf 882806691430170636) (lf 16712130745) (lf 16712130745))) (node (node (lf 11611185315) (lf 900825487650652224) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 1053944574500093992) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332689952801) (lf 8412724220483030745172) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 8781415875692177211418) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 8781623044573571514400) (lf 1138821)) (node (lf 1035927981061849222) (lf 1053952273028038728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118211393167559) (lf 1117009263874179112) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564843680) (lf 9150621013826612281444) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 112711552966797) (lf 3490135) (lf 8781587036667273412678) (lf 112711552966797)) (node (lf 12819243183) (lf 102266124582956) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871693) (lf 9150548925446248644652) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930564976683) (lf 747687707224096804) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10182981046450943836164) (lf 117656804573195) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 126458199326806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 8486367067296275890234) (lf 14430134419) (lf 14430134419)) (node (lf 1153052362329948336) (lf 693631310173995020) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14966579351) (lf 136347495235595) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 8633977032190565351452) (lf 141300197695665) (lf 141300197695665)) (node (lf 136903762043081) (lf 8634103152771341254720) (lf 136903762043081) (lf 136903762043081)) (node (lf 17248821441) (lf 765699900402040852) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 909828290939273254) (lf 1409392645)) (node (lf 129204227498147) (lf 1026937269984591883) (lf 129204227498147) (lf 129204227498147)) (node (lf 1477229061658452036) (lf 8264961094718503436332) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 8634112179769926238370) (lf 909804099670196236) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302673) (lf 3424613) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 117659958689846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7449731147) (lf 8264979114614571089974) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458493610) (lf 999890385868931110) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10404098780955983101962) (lf 12483387450) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11584825526706189451290) (lf 918820090991149084) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14497259716) (lf 9150503897146556252218) (lf 14497259716) (lf 14497259716)) (node (lf 1728691) (lf 6051225687487578062860) (lf 1728691) (lf 1728691))) (node (node (lf 123708011454621) (lf 1035922481355735084) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 8634085118581622439964) (lf 14161584323) (lf 14161584323)) (node (lf 14899822746) (lf 8412679177889687191624) (lf 14899822746) (lf 14899822746)) (node (lf 3293453) (lf 7010483406417541988374) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122439) (lf 3522881) (lf 8781623050071129653290) (lf 1122439)) (node (lf 24741897609229) (lf 1117018060974129252) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 7527136367765052981292) (lf 119311039013001) (lf 119311039013001)) (node (lf 61029808136231) (lf 130851011411988) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3342703) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 109964048269376) (lf 1466531) (lf 1466531)) (node (lf 53331750395977) (lf 7896107283534492270646) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941709) (lf 107764488667204) (lf 1941709) (lf 1941709))) (node (node (lf 51129505521691) (lf 15301640203) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564735) (lf 9150359765465805717532) (lf 1564735) (lf 1564735)) (node (lf 135804250415303) (lf 8634112156672061128762) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 7010501415318493364236) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013838499) (lf 954865381221548043) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 864791188308672552) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321423) (lf 8265105227498765598796) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 7969714100451206758426) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1269899) (lf 3244363) (lf 999913478834339920) (lf 1269899)) (node (lf 1062946280693907596) (lf 128653330300956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15772246211) (lf 7896125292435443646508) (lf 15772246211) (lf 15772246211)) (node (lf 127008828350631) (lf 101165405634586) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 136352864600136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709085556881) (lf 9150548930943806783542) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411994799) (lf 999906878543347780) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 4228128799) (lf 954848888546885643) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299327646) (lf 8486340029205837201436) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 48934106603593) (lf 7896161332227578953792) (lf 48934106603593) (lf 48934106603593)) (node (lf 958557) (lf 7969849200743446724620) (lf 958557) (lf 958557))) (node (node (lf 15369347237) (lf 954868679756480523) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 1026926274868150312) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517664) (lf 8486529211176512684116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 8191246166121964421146) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 7453232291282698944544) (lf 286725)) (node (lf 30239321546787) (lf 1035933476472012864) (lf 30239321546787) (lf 30239321546787)) (node (lf 8412670172895966150788) (lf 1008916274136809512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179297) (lf 9150593984532266614870) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 80999653353768227677749252) (lf 3457357) (lf 7674728344649111994430) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 12885426216) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 9150503889449974857772) (lf 42336231399437) (lf 42336231399437)) (node (lf 15504023753) (lf 747685508200841248) (lf 15504023753) (lf 15504023753))) (node (node (lf 3422773267) (lf 3359103) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 126457528238156) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206673) (lf 8486529194683838267446) (lf 15101206673) (lf 15101206673)) (node (lf 1958065) (lf 999907978054975558) (lf 1958065) (lf 1958065))) (node (node (lf 4228112407) (lf 1116978477548142603) (lf 4228112407) (lf 4228112407)) (node (lf 35738356260897) (lf 7822284264148849655836) (lf 35738356260897) (lf 35738356260897)) (node (lf 53332287332425) (lf 9150539929242110165056) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 8191327223218675843084) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1204359) (lf 3440941) (lf 7969786163542802956324) (lf 1204359)) (node (lf 162730472685604) (lf 1008918473160097799) (lf 162730472685604) (lf 162730472685604)) (node (lf 7896134315035445444742) (lf 1035951066443415592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778806339) (lf 101166210785318) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046286980775231620) (lf 3211615) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 117659287601196) (lf 12819226791) (lf 12819226791)) (node (lf 936861435992506508) (lf 8486529189186280128556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13355929156955920744490) (lf 891802895300214820) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10256777044239291965446) (lf 10470121500) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 128657893703776) (lf 12953526455) (lf 12953526455)) (node (lf 46734814781461) (lf 7896107285733515526202) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 792710503452540940) (lf 974931) (lf 974931))) (node (node (lf 35736342732817) (lf 864785690750451723) (lf 35736342732817) (lf 35736342732817)) (node (lf 1153027620231119008) (lf 8633995046589074866204) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1008925627905638600) (lf 7896125307828606435400) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227907) (lf 936836688792256532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 8191246172719034187814) (lf 4630814725)) (node (lf 129205167022243) (lf 1117010364392734806) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311039013063) (lf 7084387488397454164012) (lf 119311039013063) (lf 119311039013063)) (node (lf 107598678076771388835266596) (lf 87970057289748) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695883) (lf 3424615) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 136351656640566) (lf 12953460909) (lf 12953460909)) (node (lf 14027448519) (lf 7379562420672666271798) (lf 14027448519) (lf 14027448519)) (node (lf 7315742797) (lf 972870987127914538) (lf 7315742797) (lf 7315742797))) (node (node (lf 102814874558611) (lf 13422878792) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 1116978477548240924) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641470535) (lf 8634031091878768312378) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 7231817308207136849932) (lf 2023543) (lf 2023543))) (node (node (lf 8265006124671624773776) (lf 864791188308672523) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161633475) (lf 9150638988642703196188) (lf 14161633475) (lf 14161633475)) (node (lf 6510321693) (lf 8634103157169387765832) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 828759098526138390) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900799099506311300) (lf 3342661) (lf 7969876242132420296752) (lf 900799099506311300)) (node (lf 90673421238057828838834188) (lf 94568469331996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12175202411205714526218) (lf 8486367059599694495788) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911075) (lf 792716006916489238) (lf 16040911075) (lf 16040911075))) (node (node (lf 10805715085) (lf 3375481) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 125357211287616) (lf 12550824099) (lf 12550824099)) (node (lf 12396644407632502259728) (lf 7822338321638029361206) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1957999) (lf 122058139828318) (lf 1957999) (lf 1957999))) (node (node (lf 33537050976269) (lf 15704342539) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592287) (lf 7822239228152575868956) (lf 4362592287) (lf 4362592287)) (node (lf 122609976533143) (lf 7896107289032050409536) (lf 122609976533143) (lf 122609976533143)) (node (lf 1117028512710705334) (lf 828755799320117260) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013887651) (lf 1008908580441292858) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1116992771199516712) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967038111) (lf 8486529206778466173004) (lf 14967038111) (lf 14967038111)) (node (lf 3244315) (lf 7010510430214329516058) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3309863) (lf 972878685319921696) (lf 286731)) (node (lf 88858040197222780681601030) (lf 954873077803057159) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 954875276826345512) (lf 47834058006599) (lf 47834058006599)) (node (lf 141302345441489) (lf 9150621006130030886998) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112709673787525) (lf 3244369) (lf 7969885257028256448574) (lf 112709673787525)) (node (lf 4228243499) (lf 14362001448) (lf 4228243499) (lf 4228243499)) (node (lf 100344827939109294114947140) (lf 8486457131592242069548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2040037) (lf 882793497022201888) (lf 2040037) (lf 2040037))) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151123) (lf 9150639002936354357302) (lf 5839151123) (lf 5839151123)) (node (lf 1941713) (lf 972891877848842320) (lf 1941713) (lf 1941713))) (node (node (lf 10805829783) (lf 112155286634507) (lf 10805829783) (lf 10805829783)) (node (lf 1441187618913386528) (lf 8486367050803601473564) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12691792317210438565960) (lf 8634040102376557953088) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 210014640652350) (lf 101165404733460) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1335435) (lf 3211569) (lf 8781623046772594769956) (lf 1335435)) (node (lf 58827831877675) (lf 1035940073541779532) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489704943750) (lf 1117018059967332392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789635) (lf 720652915320291340) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3375457) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 128654404042796) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 9150620983040286703660) (lf 1695823) (lf 1695823)) (node (lf 130307900137643) (lf 101166210940966) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 819742003734659206) (lf 11543830572) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 9150485882748046737466) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 891789696731086860) (lf 679987) (lf 679987))) (node (node (lf 10625756950164884652048) (lf 918828887084204043) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 8486457122796149047324) (lf 4765294659) (lf 4765294659)) (node (lf 1117015867454554312) (lf 7896161336625625464904) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3514795) (lf 999890383049900052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3309887) (lf 8191210146121038413866) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 1035951068658057312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502125705) (lf 7896044227642150830124) (lf 119310502125705) (lf 119310502125705)) (node (lf 125909316706469) (lf 12349145108) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 116560715481146) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 8265006136212335362102) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 891809492369981488) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671579283) (lf 14227767303) (lf 10671579283) (lf 10671579283)) (node (lf 102816283967642) (lf 7379472334386467536924) (lf 102816283967642) (lf 102816283967642)) (node (lf 103367511432038939215151174) (lf 9150548933142830039098) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 6272613637970259607564) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 1008906381149601846) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 900814488306286632) (lf 55530236715075) (lf 55530236715075)) (node (lf 1826911) (lf 9150639012831959007304) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7969849206241004863510) (lf 3195157) (lf 3195157)))) (node (node (node (lf 109960827576452) (lf 3260743) (lf 891817192172601406) (lf 109960827576452)) (node (lf 95119232770189) (lf 109961632350236) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 7822320301741961707564) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 936831194992607254) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879456905) (lf 3473785) (lf 11879456905) (lf 11879456905)) (node (lf 1507506) (lf 112163608428616) (lf 1507506) (lf 1507506)) (node (lf 14027448525) (lf 8265096208204882935862) (lf 14027448525) (lf 14027448525)) (node (lf 7449927727) (lf 936853185225162814) (lf 7449927727) (lf 7449927727))) (node (node (lf 10738704538) (lf 16644137080) (lf 10738704538) (lf 10738704538)) (node (lf 106115691405495) (lf 7084387479601361141788) (lf 106115691405495) (lf 106115691405495)) (node (lf 8191327264458147414166) (lf 7822338327135587500096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583256) (lf 7969759128750899150860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 55528357437477) (lf 1053944574500093963) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342661) (lf 954865381221548072) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690051105) (lf 9150639015030982262860) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375389) (lf 7674611231267590848538) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548899) (lf 3457321) (lf 8191210140623480274976) (lf 548899)) (node (lf 127005875298467) (lf 1008916274136809479) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 963886874261880872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564909264) (lf 9150621011627589025888) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95118293049477) (lf 3391829) (lf 8191327254005001420868) (lf 95118293049477)) (node (lf 7449600047) (lf 15704342568) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082829) (lf 8412679162496524402732) (lf 114912724082829) (lf 114912724082829)) (node (lf 136354878750920) (lf 972865489569775648) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1243008891726479364) (lf 85771235328007) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802505322663) (lf 136353669906516) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916691) (lf 7896071256936496496698) (lf 14295916691) (lf 14295916691)) (node (lf 2105521) (lf 1071975467697684568) (lf 2105521) (lf 2105521))) (node (node (lf 12819095707) (lf 123151745089547) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 7822320292945868685340) (lf 106115691323553) (lf 106115691323553)) (node (lf 136903762043093) (lf 8634085138372831739968) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018049) (lf 936833390257324052) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597603) (lf 3359031) (lf 855785095410728998) (lf 1597603)) (node (lf 102816082665643) (lf 963886877550231636) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852103) (lf 7379517379178834346028) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007331) (lf 101164466110476) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3514795) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 109963377180726) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747535) (lf 7527109351664846848054) (lf 7449747535) (lf 7449747535)) (node (lf 129207851638955) (lf 909818393321357350) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7896026205551422750854) (lf 12214255627) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455804051498) (lf 819740897712603164) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14497259730) (lf 8412634134196832010298) (lf 14497259730) (lf 14497259730)) (node (lf 2023603) (lf 999876089398591500) (lf 2023603) (lf 2023603))) (node (node (lf 123708011454623) (lf 1008900880973791243) (lf 123708011454623) (lf 123708011454623)) (node (lf 6644359235) (lf 8486466129995403804700) (lf 6644359235) (lf 6644359235)) (node (lf 14161633435) (lf 8634031099575349706824) (lf 14161633435) (lf 14161633435)) (node (lf 3195149) (lf 5903651740395191353366) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3440961) (lf 7674755355251759988778) (lf 188423)) (node (lf 33538393350187) (lf 1117015860944044043) (lf 33538393350187) (lf 33538393350187)) (node (lf 119310502109321) (lf 8633913990591875072044) (lf 119310502109321) (lf 119310502109321)) (node (lf 1062975421309026468) (lf 114358336749588) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (node (lf 16040845519) (lf 9150449851752004452406) (lf 16040845519) (lf 16040845519)) (node (lf 15906726093) (lf 999895883427070000) (lf 15906726093) (lf 15906726093))) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 8412490002516081475612) (lf 4362575917) (lf 4362575917)) (node (lf 122610110881991) (lf 9150593969139103825978) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7305631306099873546252) (lf 7986798679) (lf 7986798679))) (node (node (lf 6644097059) (lf 864793387331960843) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 1026915279751708712) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376054815) (lf 8486457149184428113996) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 7231844337501482516506) (lf 3162391) (lf 3162391)))) (node (node (node (lf 352267) (lf 3490121) (lf 972885284000301124) (lf 352267)) (node (lf 130303739076749) (lf 123155772080156) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 8633977040986658373676) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 720660611901685786) (lf 15503777959) (lf 15503777959))) (node (node (lf 14027202705) (lf 3219847) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 125357748158536) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 8265105215404137693238) (lf 14027432137) (lf 14027432137)) (node (lf 16040943791) (lf 909834885995774020) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302559) (lf 837755301926486044) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 7896044218846057807900) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076798001593970114710) (lf 8486421113790339317824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 909828289194442764) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 125905692565667) (lf 900825483422728203) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 918839882200645672) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332555800609) (lf 8486511196778003169364) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522845) (lf 7305766421785276301338) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 828753601907441700) (lf 1204357)) (node (lf 1035927981531652230) (lf 1053952271081603083) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023060679) (lf 1008923970718318632) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214162190496) (lf 9150639028225121796196) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 6346382602072256233604) (lf 3178841) (lf 8781623065464292442182) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 105564659515436) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 8412724198492798189612) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076604459) (lf 765702105733611556) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1237015) (lf 123154362793995) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 128657222615126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728707) (lf 8633941019886220738618) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 720652908340871180) (lf 974965) (lf 974965))) (node (node (lf 14966841503) (lf 819749693805658119) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 7822338307344378200092) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709622493385) (lf 9150611986836148224064) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 101165807435796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 936849888703545382) (lf 2483134469)) (node (lf 129205167038635) (lf 1053958868151468043) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 8412535047308448284716) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 936825697434468364) (lf 1876069) (lf 1876069))) (node (node (lf 1433745) (lf 3457381) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 123157516910646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 8412553067204515938358) (lf 6375989319) (lf 6375989319)) (node (lf 1062978719843958954) (lf 1071947979906990118) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10404224882845061103626) (lf 12885426183) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11584834533905444192282) (lf 954848888546983964) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1761367) (lf 7896161328929044070458) (lf 1761367) (lf 1761367)) (node (lf 135255098540210) (lf 6272586616372495335436) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 123708011454609) (lf 1053936877918584843) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 9150593952646429409308) (lf 15235326147) (lf 15235326147)) (node (lf 14094516378) (lf 9150548940839411433544) (lf 14094516378) (lf 14094516378)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3547567) (lf 855785096081817648) (lf 1237127)) (node (lf 26941055082509) (lf 1117018059967332363) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399305) (lf 7822284272944942678060) (lf 14027399305) (lf 14027399305)) (node (lf 65427854647335) (lf 693636815114158102) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 112163071557696) (lf 1466515) (lf 1466515)) (node (lf 53331750363153) (lf 8265042165009354391606) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941677) (lf 108864000294982) (lf 1941677) (lf 1941677))) (node (node (lf 15944730714125) (lf 15436144742) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 6863008536317934354460) (lf 35738356244535) (lf 35738356244535)) (node (lf 119311441649815) (lf 9150620990736868098106) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 7969732107153134878732) (lf 16712130743) (lf 16712130743))) (node (node (lf 15235063971) (lf 954865384912748602) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 900819985864507432) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321375) (lf 8412724216084984234060) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 6272631660065350516762) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1400971) (lf 3293515) (lf 999917876880851032) (lf 1400971)) (node (lf 1062944631225090188) (lf 136349911810076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8634004080183119200394) (lf 8265060173910305767468) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805726941383) (lf 891797397742075930) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 116561923440716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14027432081) (lf 8412724203990356328502) (lf 14027432081) (lf 14027432081)) (node (lf 1076488969238724782) (lf 1071964472581406788) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6375612447) (lf 954848892238331932) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299262110) (lf 8633913981795782049820) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66526426882133) (lf 8265096213702441074752) (lf 66526426882133) (lf 66526426882133)) (node (lf 893021) (lf 7969876222341210996748) (lf 893021) (lf 893021))) (node (node (lf 125905692565637) (lf 954868683447631936) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 1053947873035026472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600452128) (lf 8634103163766457532500) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277089) (lf 8781650062872800903194) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p38693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c03c91930bf21e843e0522181fa048290fc035080d487603e8199241547e603091f8a437063c06a521983b2080a90bc41f0ae5206e40d8234a18301fc8605215854a1bfa909c05d009601a23e3c0490d1601a205bc7c7016d464e2589192a32f012402e9196a423012c86b520f809643e2906c45100d1482e07b920989920352032c02900420192903d181011548165af836316dd4806900812ea407017c0989201803e42d2037c04d00dd47fe08b87d391b21f4a8fec389035947ee3038572a3f319c410d51df816e477c3e051f78fca21aa8fac157038146f68de81b2a3e70ecc8ee51f18e820df28b9d173016d454e1469152a187173486151ef81ee47aa8f6c86b10f723dc43d51eb80fe0a6406a51e9859203528bac0b722ea048a69dcd3b0dd234e28f3c061053603528f1c18300ea478a8f2c3891705478e08091e185f246528efc8f51116138a3e5c7cb016d477634f846ca3b71f0405b5159a2b20842471c8fd11c61cc28ecc36117b532ee1b18cbaa3af0e2416051d58bea139a8b9d1730425213646c884ca29f02dc8a781b2a3a70dac4eb51d18fb61f9a8b4c019016e45a43d1481f9156207a8b5c07f22d5433e2fa90cea39f222c27351cd80be06742ad813090cb2394432487390a221ca8c0d181016d1f0e3e180b6a19f12d405b84e7219e1f028e5d1b3071d45be0ec916e84630ccc11851c9853a0dfa8e3c077046146a63a091a8a38b0d5c15a838ea3870d448e0c361071546fe485884391fa210a8dec7db0ff946ee46c881ca373065c153837ea36f224c42887bea36b207c45587bca31301ec0748275231146ce4758856a36307b417851af853608628d6c76d23571e1447488fd11f5205e46f88168f5f1ebc44c51a98e921db2475c8ed11d51f263e480b6912f23f444b51a7837a0ea28d2c7530ba21e428d1c19707054686168836b0671467e26580d4a2ff03948bf515b80be066c8ad519d80b21f1c40680b70dda085240dc0b722d2206a40cc8f5103143de02590f6a3370174078845f00d946660e9865d0429202e472880aa32f0394032519580ae02dc8ba8128a327038c05b4841921221028c8c0d107051ede47b87b6905b20b415e50c38e621e1486188e0a31f241c3c8518d8e8244ec483c7852186241a8c5d0b111714626027809ea30f23dc40d5173a2e6202a8c2c1bd0755460e0bc815b016e02248c0c7c111ea1ed28bfc07b0092027a3d6c873016e1eb43e547c58f8a02da436c8e510d9203e40788ab10e145f61d9854b083520be02590d28577021c15d87b711ee20ba8bdc08122f3131406a5177a2ea02da8b8d171016d1f6e47287daa2eb1f6c8b9c8e50f8945c63e390f1024120ce05b87c9057e1eae3d588328faf23d43eb516380ae458a8b7c2a700c20c2410c516d91b21fa23f2c8f70fc945ae0ed825090d323d4434516991ee1f0a1cbc39706fd1e863d091678ff206ba8a7d14f0ff1459605e82cca2c704043d2c0b70f861e943f2813c8fbb1f7446c880ca2c31fec3e7c8f70f9d455e03f9156a2bf1eac407515d9216233e47e88cea2b70c2c0975159901e02dc3d587c8a2af0a8c126515588ae01aa8a9c1d3041d454615d882d816e20b48a7c8f50f81453605e914b817e0e0a8a4c061054e076410c406b80ba01aa8a3c061054e076410d51458e921e3c859876aa193013486450b581da01921bec74921690dee1be80cf06f5450e068837e907f0fac29a47b18f6220fa8a0c5970ef544fe0f181e50e7d1ebe3d788f0a27b239c3d9c7b3120e44ee3a48790a23f447c420512785b20bba892c19f224e0dfa2ffc7850bfe449447d51398ebe1e4c194877aa26f214c89ac7b3120e44ba899c1db009e080a898c5110b2e14da897c7550f2144b62888536a2570e34180912990a620de4848836a24f034c2f4512591fa22c2891c6dd0f11448627f871ca23f2424473511d837a187a44ac54f112a226e484889aa2370b2c16280d4a2331c043c45117806600d431e511585460922889c2a10495444636b910f88ee1292886c76b221717ec884c8eb11da22ca883c75506c60bfa882c7450afa14342965103803e00d4200510183ba076c1a750ff86960d3c87ec07f03b60a8c12550fb8ace158408950f980ba03bc03250f780ba118403550f5818203440e1406780ba03b403350f390de43c646c87dca1df10a4876c6690ce61cfa875c2db05d943a606380cd0071439e3a1864921cb1e1445e88ed11fd438e0ee81df0e7d15be3b0856f00c6133421450e180c6133421350df8ef216ba86ec0ed031e070286dc4d701a94366076818f0385435e07690d580ba0192452c0ed00ba115c03341cb91ea22920e3c0bb0192071a0e2c1cb017a0712869c05d08be01a2868c05d08b201a2867c8f5111515d62ba87350add185630a8788a19b18243c450cb80ba131c2258428a1930174078845300cd431e3c2838b11f623f442a50c5840207e401c50c3921223e2860c2a5049942fe0f08248a17b1d043b68643217723a445dc8fd117542e63c2882911be2402281c6e50f1113c6278850301a942de3a087490d061b9c85ac76d0f1e42ce47390b19212241a857c7410b1a1dc23b7c7410e9e1dba856c5150a2e00e2855c2d106be42a61a88336a14f07841508220a147160426e90a2a14b0834112476b8e821daa851c4130875) (ReplayFast.packedGroup 6 0x4bbe31286a6a3470a8c1a291a2a5db0164438886d22be1f140078210a5d701e425e8878a5d301ec07380d4a5cf0ee42208426a5cb014405052e38f6e21aa970c0570a9623748798128a5bf0a241c4836ca5bb18cc35c4f8585120e243e4884f06d93e067c2865d1f014b6e02480a08bcb179496cc5190b714b5e0ca810902a94b5637284aaa4f3021c93c81aea5a7043c16d8154a5a303bc868c04d21a14b3e0ca812ea59b061c17c8120a5971954201840708aa14da964c5190bb616e2963c20305ba0bba962c3b90ace49aa961c155022216e2960c0ef256d4afe22e806ca57b067c2f452358c7648d233fc53f0bb119e633c867f0e7d18f631e873ea5770f141e1873e903701dc147833310350e861d08788a573131c21452b788be01b21cec39d0f114ad616c82eca5671e6c1d352b1865e0e0a957c4d3085d4ab62218428a55712d443c52a980be066c06a52a7833a04ba952c7170f114a8e36b86bea54344a41c552718da649c294fd15b253b007c86a51678fae459a94dc19b053a0e441858378a53320748b69297820204f290dc05f24354a5606781c08e271c6c3898788a527034c284529186660a3c3e08819251e004c11a528f8666060c09d528d86fe0e04945c2e1069d4a2636f827e86e70dcc06a520b853a067c9055287833e436a942c5950a2220fa941c5f909c14a061d78414a4ff1bd406a52398336017c91c527d8cb210a293dc1af011249e63db87faa4ef0ef420252758b921e12939c31906261cfa86dc2ab21b549c631686bea4df1f443dc526d8da61afa935c4d3084d493e9278116a33b037c0b0803d233949a62448088a1a703c4869526788b201aa8cec259233949963bc832ca4c7131c21352618bf206ba92fc4c70a11497638a925b8e1e1e2292cc0bf017a0dfa13bc2770f11495e0228116a4ab0ee42005253806e100a928d0e30405493e3eb87cca49b152c094524b90f2459a924c52b0231491e09191d1a3a204f2922c2db069d490e1978378a4830e141c0523f89aa0ee421451dba3b604ba91ec04b21a948a643c9228a4430ebc20b520d8db209ea903c85d0f0947ce155837ea3c71b5c3c451dda1ca191a8edc10b05dd475e32a8404835b04040bc87b90f6a1eec3ed87c10ffe048409d81ad05ea0cbc1c28378a3ab03ac24f80a2a33b021c8da8232a33303d40e151838f0a21741c643bd877e0ef439f517d85560e0215dc2870446036c01f825f057545ce07a8508a2c71f9409e51598f8204f218dc31b0e6e0c8a407c80f082d43be0c29162857701cc15d490980e6481a482c05922b1240e02c917292030a548ce48ff81b2460a47ec06321dd15be2b78570846301dc11848f9896a475247bc28923ad23d603c91dc91db01e48f948e58526478a46fc05b2331237625d917c91b705ec91047c780ba1f1a469c063241919163a186448c8f1d0c323413b80ea04ea107c059041d022e039808a846701dc119413d80ea04f209fc075027d105e02d8416810f01cc043446980f211a220ac05b0829106e02d841a8833016c20c421580b20852108c0590421084e02c82128253015c094412380ae048a092c0570249049e02b81268243015c090446780f2119a235c07908d502260398088811b01cc04645318e8a14c2297c7450a5d08d603b823488db01e4236476d8e821db23b8c7410ee114b63a2852c8c931d0c32446418e861902321c7430c85231e47688c6907723b441d481591da205245ec8ed117922de47e88f8910b23f4442482591fa20923f8c8fd0fe11e9e47287a69143239445047d191ca1f4243cc8f523b51e7e47a879e90bf23d443c485d90be2172424c85f109120ae42f882a8fef217c3fb48b5916e22d244ec8b71139226645b8898911322dc4444877916e21da3fac8b70fe9233646f88d29193237c464488791be221a43ac8df10e922fe46f88be8e632424398485192122332368c8510da1236642888dc915b2144456489390a2224a433c85110cd22ae45588da900f22ac40348a991b222a2451c8d911451ffe46c87fe8f4723dc3d1486391ee218a401c8f710051e16482878491f7240c3c248f991f61e12470c8f90f09235e48087848f5323fc3c2473191c21cc2368c8d70da100663d480188f4f1e9c00c47a38f4600623cfc79f003148ee1998183051e0db28a9c05922a546be03091aea2831d748a0511380fe444a88ac07f2229029e03d80a6814701ec051421980c2086223fc08108fd08860308220843b018410e421b80c2086a10fc061043d094603f8250849301fc124424b80fe092a126c07f049942fe03f90be849f01fc127442980c610a2097c05f025d04d602f8134826f017c09b406d80ba01b2050c07b0141027e03d809e814b01ec052413380be04ca098c05f026101a602e806882ab01f40aa442b80c610aa216c0630859109e0318426a1c30f04870482f81e220ba452c04d1149429e03090a6a4730aac8cf52378ffa06b285ac05f216948d631c80389053237c41452338e061e22918c79d0f1148be02f818f025d48b6372827aa403017c0c79200a457088c15e50b5809242d2914c88b09c907c612a81f0a44f064c30381c2a44b0a2415f52238c0e0712217c063085d212e3ed884aa37717a48c9c5190b7d220636c827c8fd346ec3f4484f9156213a3f1c85111011f0647a87e28f43)) (q (ReplayFast.packedGroup 6 0x1792923c18102020564923544781ca01a2a22c233104223643784f3d9e7a1bc2a21d30b0ee1510626886b1079211faa1fc139067150f647488bb0c8150ee28894398eca1cfaa18c6cb286150de28a8402a86b0f5ca19c6250c8150c61ea8640a85f06449d1542d88ee12aa444c6230d9619042478889118150ae46b8887092550a63b2856ca84f0b7c17843f58dca027413e43e387c60fd401c521f803e487aa12c6cd06ae07bc15a8268a8470d8c9db54218dd2198a82fd031207a1a7c8224fc79f8e40cc17c905ea83f1d042c685c726054fee2e1874527f550760f78648a8371d149f154198b3a4fc2a0bc927010201f42df94158e7a0bbaa09c1c3074d50462cd93f0a81723a43b653fb85a24feaa04c6d72625501e369808100fe01f435f87390b7d4fee1b58f90a7db22642964f9f8dce1e3a7c7c6c3262524ce7cf8f8f02b63ca2493c92712ee24ca8d5c6dd281127c6040807d0b79279e03d807f0dc64fb24e2c59f0a6925de03d807f058e4fea493c32b12de249c4e2940112ed278e03d807d280d25de4f8874112ee0d6c4f189e70b8e46ac90bc74f0ed93d3e3b0921693e3020403f86c90d9a27c493889ea93c725dc1ad874f0e8202043ce8fdf13be172c964878913c61b0c2bf93029e83164c8964f3d91561f22755c74106d60df2493c253003a249c1cd90d71d563d3c7a0940b1e793d3e03f807d1cf53aae00e90d707360314017821900fe50447a79413125a3aac1118ec0a82701fc74f4f4f873e1e2400e802f04a63d3aa08c3930736094c03d83331ee2502c7ae4f7184ba09547b8540b873e1e2400e802f1e9f1b6c1014927a802249c129822f1e9e502aa07c79b26d1503606380c3010201f49f985e90b79502e040807d0b7e409639e82f09e9f020400e807f005e080c9388968924f3d3c4934f4180f601f412e82551e813d767ae825920495026040807b09f612a27cec6250c853e361c183a89e9f01fc7c68f4f02b6057c7ce4f4f9f1a01ec03f8f2502b23d3aa03c1bd02e150163d4940391d61dc2a00c07b00fa05ca7f0c22f0d493f7e040807d27fd3cf603d807f00fa3cf47ef82591fc14ffe28985bea7fb199c39f53fb8dbe09f29fcc8cd108d4fde46b88bf0c813e3603d807f00fa3cfc7e881611f194fb60fe827ea7c30c049fa876c920f241c3c74f9186a64f827a9cf531f213e863a793f69ea74fb47d0815f1ea53e467c88fd4a7ef0c043b593f58f6223ca9f9c08100fa464a9f8c75d0ef53d2e0b081591e954d6e9ad852ca7df1d049814f919f2205847a253ed82b2056c7954f5b82be3d6a9f5c2a103c2086a9edc29b27b54fa602880a2a7cf306c60783d518094f9626988fca7c71b2437488b712164f229f0c6c9045e2384420833683cf079c0f4873ea7bf1cfc0f4834ea7bb01dc14287c8a7b7076410d53d989720ecc20d91ed08d94f5e30385e88f3f01640e7879ea55b0ee495653d5897a0ecc32e841aa7a7197420c53d1820245d29e7c0db01be38ba9e6c0e904da028a9e5c197068a05529e4c7510f1d4f1e07993c5832203529e1c0f32783064c06a53bf89aa10b29dec29904d64eee0ed8248a77342ec3b653b786ae0e322b2c51b0aca0f1439f472980be1ca29dac51926354ece3128646a763014c93b53af890a120c796536d86f60b6c9b6837b032207049d6c14b069d1ca60318574860703d40738f3285fb0bf439483029f630a1c1458fb0a36b096404391b5238d4eae05f81c8a7531a7c23453a7a2da1eec04453a5853a0b32924c04524914e8e03f82a301a94e8636b86baa73f0a9c10c539d81fa040478e517580ae45d29cdc05300714e6631a93978ec61cfa9cac28503a20954119539381a6030410d802100d14e462ab938f89a610b29b3c4cd26cd45de0bd9177024d4e360cb834505460de29c5c34522294e26351938786ba4e161168348a707164c2cc8400a1670dac3b790b30f214e0604e8174a6ff0a741c1537da1621e329bdc20d206d4de65ba83591a294dde3118642a6eb17f49b9c8b512214dc628c85baa6df0b1c1d5483f8a2620fa9b6c19126d70a8c1c0534786a24d1a9b4c6d30f114d9e1e08428a6cb1b7c3c453638a2614d29b0c4990f1114c69ad853088131b0c9af43ff87fe008c204535f8f261e229aec0eb01454d6e44c88faa6b31e543c453578a2614da9aac47725914d4e47491a8a5f31b1497c5351829649129a7c89711761904395852ca69b17241ec8490a6971b6c3c453498a2614ea9a3c36106754d160fe82f0a6870b6c1785341813a4cfe0a58172a65f1d2431684770b724cbc35c533d8dce1e3299dc3f70a754ce63b28576a66f144429c53358ba2160c2fe53338f3a185a998c7990a02187a997c6e70b9e1e32996c8d7119a1a9a411c85110454cae4748770a65313d4888532787ee195a992c23f069d4c8e2e785baa6431e643c4531f8c5a1ae298ec4770b714c6e0a585baa5e34bc44595319913223c43b5531785460dfa98ac8e90ed54c4e3cd8788a62318c43178038a5eb171c97a530f8b1214b41e68175095a068426c8600a61b144c2dc51e9858647a2985d1b307194c263618788a60f0d741c65305847e1aea981d1ab0ed54c0611f8348a5ff08fc97ec2db06914bee0ed824aa5f301e403b92eea5ef23ac46852f580ea01cc979c359035205a2978c8eb0ed5) (q (ReplayFast.packedGroup 6 0xa1c0e7825f1212022c20887b91016084274fc22328d9396e12c825f1d3d392638887889c8b09644844e219e16121c71f4a5d8296519a523c76b26fa239a3d6c76528ed0416082837d80c6017472941d78d0a51d2082c10500ba396c3d685db12ad041602e8e5b0f5a10c40828323292a16b472c410580ba0184725805f1c86393c02a94b71c8e05eca5c8e590c06395ca4884b3086603843bc8105082615242a681d705f60bdc03c80751caa16d472242fb80ba01847258295050e39743838e4c85ef05ec05b87c90ffe457c17b41d780ba3964727877900c2392c71081cf03ae075472488b911ce1954322876b14b90bde0bd821505ea0cb41c281b283ab075c0ea8730820b01740308e4b00be390c7108055123a291c17b82fb05260be43e2919510da005408181050836197c32d94ba85f70174710837c85ef197414a87c510da106c00a83b7076a465417d82f729771dac39888e6a97315144aa54b78c0e182ca5ace59086e395a3d6c05d0bd649bc19194b51cae1eb472c4fb190de21b487887c5001a048a3d6c431019a02ec284907900ba0184725805f1c86018c72980550b5e16b429f8511294a14ec7238495093e05ec72a8e2b00f212e406c87190e0a393472e8fb10f5a4f52a5ac5eb1d7f0c8c75f54b38c4a1b1432154b18ee210f443b88f0a95f1c4495254ad850e01543e1946d0f46197c32d8103020a1cc4473876b12d523fe03a88fea95721ec40454a98c461902a49c7612925529698994a38192527e05d81c8a6771c5484151d78056006c8eb526f8f4a017403184df1dbd3f6632a827504053d5e0b0926e9e933d247ec815f1ead3d260b081591e91491e32887889e33144499d4f098e921e32779c4770d71137e19184df1d7f16344b544df80c61e9402e8f0500c23ad402f8e6d09b6137c2188323019202ec2d6853f1d7e3a440e181c907263bb40c382f90526239473f816b1c76394c03980fd23293afe02e87a500c6017c736817b06463c1421885ad0a7e018475a84db09be394c07e8fc31d6f0a541438f090e0e3b3a73cc6e5013a12b273ac39f0f111e9621b843106460334064805d0f4a17a42d68f148f4b137c26e84db086e527c3cd87030e2e1e9473a80c90176018402f805d00aa3af47328ebf1d5a16d41458eb700f20ecc23387e30f9605ec0e48e869ceb146473c85b51ce939e606580c900c6017c02e8f190aee19743b2876107023bcc4ea4e758a7e0c8c06480bb00ba072473a8e9b1d260ecc9ea91ed08cd39d64a0896b03521dc449188e7029642c449c8e5f86c244ea3d2c43109be136c21b8433293e1e6c3818323019a032402e94a30bd214fc06480bb00be017402a81c91cf239d414a92471cc2390c72f80ff02b201d40bc87a4a48f01747418e771c8a05ec07e8fc29d0701d49e84e7580be017473a8e831cba491c74d4e7980c2017c02e8e651cf2392c9238e86a9473c5477e85bb26e214cc2d2549f886610dc26d84dd08620c8c02e949f1df6528c02e8efd0646144c2d6853f294a16fc3c494a7819a00aca4454a580ba018475985b51dee0ecc233887d10da4f5488c8efea947017421984371df610c42d754a18766119a9e8c18127a1527e2188a2fa93a1e22512ca25082628baa4ec02b00361b743288402a4df02249378118a9131b74369847e923701740398079123638dc24d8ee09f8724548ba4597852a0a1c77487071d950c8e1918fc30ef2526c21894890b2e52743449474a93b1de402e80631dbd5226031805d1dbe10c402e802b003610cca448edca9371a544a354998b8617f2a0ec6cd28395246031805d1ca3394c2198e5087a30f448b454898d1e10129f8c02b003619442024fc39f86522402e8f14a08f14342964fc380c60184a3994910f2e0cac3bd93f129121d6ca4a895528f63f0c2a29046a8e71d7c1949472a9230c8c06480bb00ba07244ab85f929123a62a45c2231da90c8ea4594910646525e06680c900c6017ca4385e8a92b255c4a3858112a9524e031805f0a2215caa48c0cd01921d742f44fc380c2017c7e1868d28f5523e4e78a4f041a2652a3dc92928f624d2a45d48b06465236031805f00ba3c5473985451e0d522e02f832300c615d44aa5489819a0324031805f0bd21d74a43c5190ae5521610a87dd0251420e83c8788a0fb1b5423f5079819a02ec36e85089de7017c02e8e7305f23bca457c32b03910c8e34a94850ee61de42bc806100be00ac00d90790b2e255c4a389510ea2170c2fd88af21621e441ae8323126a1a3c494895b080a08341eb9038a0f31de406680c900c217a48219485019203342f4877900c641f438290790cba420aa42c68912bd520e1b1912f29030e2ca3fc85d122551f60a5816ea8f708344af547984d60b32a3bc2e1064951d64af894708262552a39c06100be0b641904ed99db21974767547188c201b2a37d0d50042086296fc17d25bd51b61438904a25706040c1912aa8d71ce439e81eaa8d30944a33c2e1069551962af8130a8c70ebc21a8414a8c3073ca2fc295042151760249446a2ab01348aa4539804600ac0188037215a14e2a2dc4b10906516623383db10ca21f2a2bc4d50851515606880c10391514e06080bf0dfd514614580db0f89513e89f821890ff11a437888ab10fd46d614291b4a89b015c0c487c8a8970a3410a544988de) (ReplayFast.packedGroup 6 0x39a407e925d1dc60bec25984331dba1e940c4854b1f863b2c73e87d90f9e236c06480bb0056006c20084030a46194432a83a11d46010c8fa81188f5b39f43ec87cf00ba0bec92e8ee308663b74082805f1cd203f421880730006246c71b84810f593f0e02e805f1cd20184757828701c63f0a3d2c8db00ba0bec92e8ee326fa018402f8ee70c0e1e941918a5528a2273c18d949186ba519aa28c32314aa017402f8e6900c23abc17c94669cfb236c02e82fb24ba3b8c9be810500be39a407e80611d5e4b348418ee70c0e1e94191946714a9236e02e925d1dc60bec259810500be39a407e80611d5e032c06480551d1a24540bd80e109b639f43ed92cd11b63b6c17a9451016e1ffc920d2410365514602e80611d5e08244944e7d80ba017c734817b00c23abc02a80270ffa1f140d78293051a055c0ac8edb1cfa3b0a937c54112a9495e2a58954a10706247abc54b02451eb605d802b0036028420081570f593c06015801b1d8b12543ef4e7f8946100a726c25f010d390e015801b0caa100c36e8e4c9233390c30894a48fbf4d5c20047ad8a46046226dc5eb1cfd12861b0946685f7018c02e810500be3b7c73680fd05f63d5c78287ad1d2205ec09187db0ffa136c3ef8f031232036425049198bd60174031805f1cda05ec0d781610943128471d47df8bd60174031805f1cda05ec07e81230fb61ff43f088ad0176006c07081af02ae058471d80a1013e1b943c486051e0e12d42ec44db80ba018c02f8e6d020a3b7c17d87ad1d2205ec07e81230fb61ff43ef87ab0fb210c448c8f0301c239fc0d7815702c2136c71d4e7f8bea49ba26dc05d00c6017c736817b01fa048c3ef87ab0176006c04f825309b6420c76244db81c20174031805f1cda05ec07e81230fb61ff43ec918700c23ad4064802700ee0a340e99175238e136c19781af02aa056473f491980ba018c74880cd0176142448c8f01007a011471d849f1de93c0624087b700ba018c02f8e6d01fa018475a805511ca38ec24f8ef5092e420c7808ec507623ada841c0bb0036027c129806100c6017475a908304da3a9c7678223050e037c15e48e582c22392841c0bb003609bc04f491989021f3c3db805d00c6017c7368e9101fa055c48c8e3b093e495c77a4eb780ee074c3d14919807a239606c80888f5b018c02e8f571e0a017c73680fd08622464a51839f0f5a420c78147ada9460174031805f1cda0e4c776818700c23ad41cd8ecf050e0be43d680e31d6e465447280731cfe05ac71d4eb780ba018c2588f01294e393248cc05d00c6017c73680fd1eae3c143d681bd0c22184c3038f031e0e246448e8eb71c923b3a75bc05d00c6017c7368189096a018475a80cb01920a1c071919505ea0be41c08eec9233018c02e8f571e0a184402f8e6d0c0e3c1c0c48f03096a184c07e87ad037a018475a80bb0b26246473f80751d6e392476780e311ca465477682f526d93ade02e806300c23adc75a491980ba018c781815700c23ad4218805502d638ec3c48073007a03749f88ef524d21c443da8ecf050e21e23d6c06100c6017475a805f1cda032405d8027244e07040e18f0707360e4c30881891d9e3bb4781828701c60be425a88e5232a39fc48c891d0f5a05527abcf570b0e018c02f857912aa255c2ed85749eaf15e4031805f26ae28dc2ba85cf0bb60c8c520ca390b1a2902729d35727e10bee17d879900ba018c92e8f0308621e2436e894d293a529c77a84831e01393e0b0927a940f00f406c8f56915f1ce429d42fb80ba018c76f853f00ba018c21880c90176525478285ad06460bec7818a07115e3a4217dc53f00c60174a4a8f050b5a0c8c2e785a7019a02ec28485130b72125429d41059ca60bec0828e4f08621de47c5c5af0b5a3c2e288853a8c1f3a3c74a84331d21041617d8e530c1e041273ac2872451183e7c586110c1e1e242e78e749cfb4f2c73e44a18c1e1e243c384a11e1539761438e5ca677017c02e8e6b20f310cc7374f8b80ba524472b4e758f0e1c3c30e4e5d851a3b0272ac60f0f11393699094a49c971d842bb4e4784be022a721c61120f129863cc861c940f17d44ab437d8bb222b43f042fb886200ac00d82fb08060df4503843103ad281e08285cf00c6017c72984310056006c17d84010a6615dc39b84030caa0bc24f6c05f00ba05fc0c48e6085f70bec4f6805d09f6395a4f6c2fb06fa10c4082805f13da152c99d8f8a93db0bec082837d00ba12fc02f8e571c86281c24a849f03123954715805d00c2392c02a87050e32397472693d510da514217dc10506fa12fc7278e53086227b41fb82fb0bd6437a17dc05d140e0fdc17d805f1c860624240843100aa48a40708e4721be184c9a54a0780e601e4715849b1ca927b61be805d1ca6041402f8e430a96120425f84310056006c20289ed00ba017c7218189293a281c72380e109ca222c0e585d8940f52942c9895493db393c02e8105019202ec2f585f50dba391c73a81c893ab224c27249bd937a281c4f68a6113aa530e11790aaa9831ebc3b854bf80c6017c39c87330aed52f63c487770b5d393e02e8e4ea9771cf439b8576a9731d343b54e53a4ba394aa5bc0cb01921e741c054b588625252729c06300ba52d4729547783a62412a33d13d23514df6031805d1dbe3b9421b8ee29e17006c9b2935c9213)))) (q (q (ReplayFast.packedGroup 6 0x42f215dc9570b12526c4b541f38cba517a00cc2fb003207cc02f805d086239c421b84351cde39aca4e87a3219a1ca49378e7283e7017c02e80190b2e0bec21880c901760184015801b03e60df47328e6112323d34a5181c326760e141cd81571cce390c73187890576194473f8e2c86fb017400c805f00c239940f9859705f6497499d8e6f0966136c3bc94af14aa399c143837d00ba017c0308e65086200ac00d84030caa398c111899486fb120448f80e10342015491489ed02fa519a17bc1611c9907ce92e801905f610c499d949d2641075632a816385b20bc208ec4331e2104160b580a080330474208859705f610c400c81051e16437a082c1630b590066208859700321de44b54019823a10442bc82fb0862018c030876900322554a3a85ab0a96153429d876b0e6a1ce4473868321624cf200cc11d020a03f417d8019086612cc29f85eb00ba176c77e818906fa420a00cc4110af21dc4477887511ce04147a089510e82245407e82fb00c2017402a843d075e01141e9852707ae25344ad86e10e92006472a8eb8803342c40ea801921e2420c9668790823b10442bc8597079a04743bc94b112d5046e09187d90f9e046a0ebc6850809058e92b8322823b10c420882fb0056006c08e84db12ae058c201938303ad058e082811d09b603840bd848102c600f472741638822165c3bc8481020a047426d80e102f60bec25980fd0862058c1fb85ab0a7e048c4ea87e082c7041408e84110b2e1de44b58741090210c426d8957122a03840bd82fb096615e407e80550056006c202852323ea104c206854b0a9a15243b588ef11ce23cc40b885d03e60bdc02184a309be1e7c20787cd0ff20a4c08c81b302c60e2a26fc06100ba3ada251c17b00c2017424c8e311d7a128c3d64499839e3a7a17bc06100ba015474e94af03aa3a8414382f683e7245402a81ed125208ac73a8226823b0bec25984310822041407e859700c2017400d80290932184c75f8e871c5e1de4a5785ad0b5e3a2c2918287023a120424d84a31e323a4c03c83b303e63a1410186970f1209bc32c87031d123a6c34f887e83e70bec02e80611d0e038c20885970ef2388c2598579020a03f402181cf04461e7ca56888b0312137c272411d80ba018474380bb0056006c20180a3014218fc32a825302ae3a1402181cf044607cc40287d30239184e24c82fb0862104408288070c2628ba403c431096602ec030805d0056006c7438e2f295e3a2c07182871212100c05193830c7e194432a82531d0a1e2402181cf044618140f98e99100e152c48e944c9213017471784a32641126617d84d90862104408280fd0b2e0174041803d121212644d68f411c6e3a4c2428e77086200ac00d84030d0a289271bc4310056006c3098e37248e100a71bc60701ba020c25984d90862032c01484a90dca1b5c125807300c2017402a8e430e22396c7568ed71da23b0472e8189076638da72dc05d1cb624ba4d6c431135a3afe7a68a2e935b10c4015801b1d7e100c32889ac9d7f020c26c84311cef527425444998822041417d8597121210c407e8ebf09323f0c1fb80dd010601cc259843100c2017c02e8027003600a43c487770b5a14fc7a68e8702ea52bc74582870f363c04932820305ea1d9416c827d232a0c940c093cb1ced3c0602e8e8b01063a141408f009f8710c424c8ebf0b2e1e244d68f4d873e528a4d6c01b086200ac201808300ba1954a578e8505023a2c12f89b509ba26b224cc0cd0056006c24c907d08053c0612f892e9d7f00ac218801b1d7e100c32893209d7f1e649b0490981ba00f4041843100c2017402a802b003610049f884811d7e3c048eb8f4d1d0e3a149b08605295e3a647458189044624227a6c61326c13c0621894bc9d7f10c49f8802b0036100426c84a89d6f52bc756440f81c205ec259840f22e206cc0d782f906b20e2a73ec6030bd1394e0bd80df22e938de75b87c29483471c40f93dc881f1ff43fc87db10f2103c091491b87220e0246dc07300f23d923d6c6050f111e960b081591e991e8e3d294b4882310443d182fa8f4b018c02f8575225a173c1918a410b0e162c52a47a38a8a018c02f89550aea173c2ed8ebf12ad104608280fd05f610c402e87a31d2e05ec3d284b30822103c25c8f0f12be25540918f0d29261f6478089510f6e3bec1e98045129a239424b8e408f4b017408287a3122a3a5c0308ebb05f61e9417a82f91de21eb402e8e971e1e136c4ab94b70c3d1eb60bd806100ba3aec07e80cd0192015438c8ed5050e037c05b91750ffe14fc2a5948d0bd2032c06485eb24811e9648a817b00ba03f402a87a522e2038406f8f0f0e323b523d1c43100ba0bec92e8f0f08663bec3d18e5326411e8e2cb82fb24ba0174787810501fa12cc3d194a28f4b018402e8ebb050e0a5476a87071e2d1e8e030805d1d7601541cd83931daa3bc414380e305f2061c48a91708b2f0bec082805f00ba006c0148e6901fa4974771843309663b743d281890a963f0c7658597007a010c71b8fd91d45165e48d87ad00ba10c4082805f1cd203f492e8ee305f612cc2198edd0f4a06242a58e7d0fb21f3c46d80611d5e01549be91d71d46073c3d183b31dc2126c71b80dd0b2e45d29bec05d00be39a407e80c90176148c08c8157038647d67a0895492370174218810500be) (q (ReplayFast.packedGroup 6 0x404e80990930bf2405a809c5f30be2404a80ad015212217d484a556b85ce0ba401c55698ed61d3c3a68cccaacf07240b8556582de05cc07381c899ef1d343a78cf6aac704648b081aeaac30eec23f53898c521ba49c493c8aabf557c36386c9190d557e65886cf1bdd55760dc83a8aab71b6c9af5481a9021e3a9c2c2e1270955662e885831239555e2068cacaaab171c2e28ba6aaa704bc2bb555197861b345ad554f86c64692aa6c7630c6e1cfaaa2c7390e6a5512aa5c34f06960a8c12555498dba4c4aaa3c4dd0bf5551610b8682aa871cec1a455418a6a0f349dc553fa1761daaa9ec8d129dd54ee6cc85c7172554e62e28bbaaa6f1d04a0255358ec21cfaa99c6c50d922d5aa85c6c52a1554c61708375069154bea978ba90b8a2efaa97c5cd0b8e379289ac0df093117de1b191350bee17b489bd137071944d61b1876f2932239c2f79134aa5354a42e285c7174554b6a968d730b9a2e2aa96c5c50b8e2e12a95c5cd168154a66ef85cd1771549e289952580a614eaa91c2b5218d457637494ef22ba4f229b6c6df26d9548637382af0e39442e8858770a7731b149dc9432aa3f1b3445b551d87ae49049f6d3ed1181546e2a59174aa330864341535b8d960f649ad55178b0e0f5c2965515917a215aa89c05308091e3637487510f1954461ec934eaa1f07bc85e550d89ee39e2a85c6c918c9542611692eeaa0f126479155058b92235aa81c5c316d14c1e0d09306913b188c3a590bc8a9f22d444e88990ea614342e8854eaa030b843b18320a9ff4d9c2b653738ba24dca9adc74526b553f627d861ca9f713ec30b54f986ba0d22a7bc58b0edd53d63b0841f0ad953ce3a5876ca9e353bc65754e98d8a53a2a77c6290dd21a82a76c085092153aea7586cd0d963212a75cca90d9e37a2a74c6c90d8e3202a73c6570d221002a72c0191391538ea7194e5173e17145d554e58b8e17346e954e38b92170c2e58ba0a9c3013c05054df976617346ed54dd9ade17345c354db8352460aa6cc3630719535e157827aa9ab131430b54d38d8e1b146ef54d18d8e1b146f554cfa1761dc2995d34f2655533609c9370a99714840a985baa993131423f54c78d961032a62c3c1099a11faa5ed091211e10cc84454b785c20ddc1a454b58c4a1b14a58d0e50c8552be2c28af6a95b06a459154a7a15a14daa52c58d15ed528e0d48a7ca5e34bc42fe549d87f214ea510c019144127d600c89f4a93706a4a4cc36326f9287600c8a1ca92b065c1bf548d8b124c3c3b8547587da39e227cc4f901a9472e8e5876aa5df1b14977545f8eaa0d8c3c7545b8e4a1daa987c8e911e2225c45a930ea8a34de4486544b8e721ccc2b6544783da0f3432b4ead8e6e15b2468c7491d5a23426d7c5830b1a36ba2a7c52d0a9e10cc2fd543d8a3a1cfaa1ac51d025a4ce2a08d25d09594fc606781c8a7bb44243b8513da27a1daa354c6290dd21aa29ebc5d10bf94dce8d2937329314f4e341868d084d4f1e27a85a30c2d4ece02984aca70706a49bed30b0edd4de647591a8a6df063406a536d858e24229b0c3fb09594cf645b9352a2ef015c8bb4dc98b0e16246e4533b8e9242f2997d16b05014c7e0f082a104a14b8605f80bd04a200cc0aa4dbf8b0e16242bd8dbea5b7161c2bd8af2a033104c80c52cf8b062c326a9c6e91aa54b2e8df878e90ff12f443f50b38eaa42ca94fc053259549e606c9278a4df1b5c997481b8306206a17bc0df05ed49a6076806ca36b0ec4a2d4f7181b646d27aecf711eb922261ea88888583038c160525783124b828cec285233938c63628e308aa71d342a94a4780f6291a2a4c6d90a91391e01f8e46a48f061409f52418d8a50d28fac4c127a5475e06e9268a38f0a749e3516983264f5a118c28f046123e607088f891ef037c47b48f5897a23d2476c4b911d9237e14888de91bb016c46e430583c60c12403c4b1100d239601e88e4a2271e6c9b750db831e04c285fc363225d41f60cf917c9fbb04249674fd981de4a7a3e3c0e50f8d234e07788d29f871b5498f4f5b8f2a5042768c2a1217d09ce357849d04e63b4478c80a29e9b11fc28983bb0a753c6601080230496034c23f4f11829616f2780c14b1daf16ec39e834e9da302fc060824b006e11fa760c4d71d7f0a9406a4eb789a6155c9734ead91d61db2750c1bd0c393a7e0a589ac9d17076410c4e858b2a14d273fc59f26c539de41282649ceb07bc3669376902707bc366822726ee22ec4094305860a0872733c1d90439399639e83209cc70e4c9b64e5b85b60d2a727c0eb014939360e9944a9c874de41a88355170d38de1a88355171138c61ec93b28aa715fc28685529c5f29cc537858b14fd1e963d28f5b1fb938b63b287630855388e1ec83d71805291e02e80e521b528e63ee8126946f012422f9446945f1174a2e4a2581ca4b6a4eac1db040526b628985ba92af18dc01c491d8e92291a48cc3b924c524263cd871c900f0ec42418466900b0d3c1c147d38cde515a3d6c1e122251e8e07694708f3f04248ad46138dae18e423a86b88b2f03cc0e482cd0a9b1e649b24549847e09ea293c29b0435137e028809e89b701d4080818122d1128e0e19231038110f60779470882301b403580c10046109a207c6cb0c8110363a58623287a1db21bec37d1472160c51b437d8b1215fc52142fb8d96) (ReplayFast.packedGroup 6 0x4f8e0a285baa383051cab84ce599b6337c2c48ce49b9f59dc1774dc58ec659cc39f4db9ac92599a6b5cdc51ad61dc46dc4d6b9b8a23a4479882510ba09a43648d6b238234b26e6c361196937161a983571a2133161ab8dc52c920e2c42a8853104a210c8588269198a1b246af91a11a1d37161ab876b11d223cc412885d04d20e2cae186c906c2330a66bccd71b0d353e6ab85d11a9d21fe34f887e9b7337146e78db91ada373469785c30e8a4f8ab2fc17b22e94fee16e82f0a3b359b48ec8bdc99af335c6cc8d2127f6368a765d6592cbd3a8e7658ea2a123424c84856858b1a3492b41c3212d03043439f53e386c24f8ab3fc765287959f635f86f7049159ee47488ef108621d49a38c4918aa314462790a3189559e632a964eacef0b7416f8038aceb0fa4b30567385c659cab1cc061019658e28eac05123a9595e62a86e918ad56d6ada8c68ac5358a47034ecbacae3b2ab39c2e5007159c62648508acdf07f4b27566d86c60dac5f4566b8032262a6c8c2a90435363e578858915e936366b88d8d1b1e3644363953cacd31b6c95256658b8a5992b20d6412ac9599e690836b19ad599626e8600acc7173c2dc4d61829216fa69dc36106a21e448df833a923b46a448e946711e20d8445a8d3b1aa617142fd8d610bf95986a1382f105ba00e2b2fc91d28ce59741b5965aacbb33543748cd2acb7347c3748d1cacb346a4a3388e706c20d8c8588cc30f1a33026a9cd531aa935863a4946706c20e1c9f78d3b09ba1b1c6964d5f9ac21ba46af565784463abab2ac35f06a24df2b17d62f15d9594e3b2851d05ca1cfab28c5cf1e11593e17982f105b20cb2b26c1fd050134f66a48d3d07a634baac9c09d09514b2e1b0835125960cea65dc361197555e6abc8cf4aaeb55d46b68d870b0e3662abad5750b1616246b44cc5a8be33143a88d0c998b517c662878ea0c341c48308389201d42a61b090a8a5b74b6cac9564b9a2a0dac665564986c633161b08cc4ac8f05142df56459076243267ec74919f9590e0c985e8ac83064c0b7563f85a258f61069106ac77042c2b9481b83a6206ab1cc05f01920dfc18d5637812205c2b19c5210b7551461b091f09daf18b436c823f0d7658cc0a58ed7069a0aac0cf928c9e135144784563590321fe21b9c36322890dc61b88372ac6708fc0fe82db25fa0bb41c88548ac632b8456e857d15c558be570857f15c558b63a48743277214a499e4b1f962a15fc58f561dac3a2c5ab15c36323e158a6552858b1541589e58a858b15f558962c58b0cac472a942bf8aa6ac4335942c28d7cac3f0f5cad8561d95fa15f459052a78ae64a9c2b6561b8c4a50c24d4c019135158661169614ac2f052c2df4e0f8ea2383ab0ac4650d4d584e05f80bd070158461dc842aac1f1894350560d85b657227cec7491f39582e0f695fea66306f42cc9330ac13176c9da56078bb6185ab02d1b709c940be0f790e69f1341ac7c4825f205d580e0a5957eac03168c99855ff865a0bb267ec7530eaa33f2afec32b074d57eea3f878eabf3173c53055f787ae507227ec3d5283913b627e84ed01a957d62c18b1aabe7020c0ba49578ec21cfc31ac63512ad57c6aa68038abdf07b485e55ed82960d2aaf5c74f2bc157a61f2853aabcf1444896853b0b2a579602984032bc700dc1014f9d8d8a07bc7ce55e18c4a1b14a87513d8e9244f2a67d4cf0c85500e8d294031219577e2c18589191157760a590feabb714ec1e68648ab170d5cac555d98d8a3e72aebc5952259575636e84acaba7209442a55d18d9a1b1465855cfa36e1382520c28514815736071828b1059572e36686c519213e763b590bb1f392c662bf8b18ab930cb4177520786ae481c9db55c7865a43aaae2c3d907ae36a2ae1c363071522a605b88a90bb156ee0f795ba90ef21dc4605375a6ea1e42ae0c2e92a9556fe16d832b05dd56f68d283870bf956ee15a8262ab730f64ad855b78dba4d7aadac6e918cd56ce31286a2a7bf4f7caa555b1a1ca50caad7c2671056230aad6c0ed02e913e6106866289d713ac27c53ff82964ffaad5c14b2ae153ae1de8402a9d353a4a7554b58e8652d2ac9d59315e156a62e79466ab2b565457a55a7818217a2ad2c14b05b6568e87f82f0ab43146c862559f90aa4712acec51b0e7d566e23283cd094956663e7886aab2f0ca489355958afa2c62ac9c5811619564610082f0ab1f55fcac6c05102e54dae1848348856f0d3c9b5834a85630adc15880b6ab170ad4a415319899e11fa882c74d26324412ac4c5cf2769561e26c85cf0bf55616473876c99db33b436786c7188533b667686c91871560e26e910cab03560436786c7192156066ec86c918f555fe0b7817301ce028a9cbc62b272d55f66d285c51b6155ee2c4858b15e94d86370809926c155e6682858719c955d6aba8d7eaaef0ad41c555758b1a359284fccef0b16337a70bc1a102e9381e5948afd0b0e2c5a6f9cdc51c32381c70b84130dd2427a6dfc4c908de12926ddc4cf0bd1251e00c8946804b01f4012956e9b5f36ec6df8daf1be537c6ab583489b7737c46dd95749be337c46fd85851b6136ee2bf858b1b7555d66e2857d1c0d37ce6f985811b7155ce2d68534aae355941a5819102dd55be1a5834d00fe55aaab6c07d00fe0d32849c5830b1a2bca848caf50b0a2c6280bc0bb0071))) (q (ReplayFast.packedGroup 6 0x37ec2e28dda943b170c2e48de493931b6cb2449bd8db65a424d4d06704b23dfa1e3c9a9078e4f443b888e910861a1463095a5143a0b7c16c94011d9626f42e789c8943b050436d83c71352195425581f90c9a08049e8868518c250040b98175031a340c4a39455210217a450e4d0383f208043b888e91086569476585cf137a28764e4803520d52726862851f0b7126f650e89c90dd226f2661d25d095126a61e3868518c256949e882f10e7a0b64b318eca923b3d748248f6904be4082350c0b90186559a1e3c1410db60f1c350865528211a861e3846527a21dc447488cf10861a1463095a50db60bc439d82dd05be0b6492e865726c2409c50e89a9202626f223cc78b1f0d0f1e63095a527a2050436d86a1078e0b64175878902e60dec38185b50b5e41fa1e3c14118c24f44350820103f2330c1e3802b0c9a020434295a50db611e43c48703123a173c2da8ecb02e24204b21491d85de05d490881a10c9a1cfc2d795a50caa1dc4479885d065a42048118d03123a33b46a98357238a56046a64d039e2a422c6c64cc388fe426487446a1ab4a3434232877111e621743428f5f2b2205d439e82d903421a846618d03228931863428c60a04f0204b354c618db61e243818fc308ee18b436d87890e061aec03f8fc327a21dc4b348141204e31840fc82490196310e84c8c43218931869b3822d0db6195c7af83cd0042564488a82f302e61cf439b81390b6a437c2b68c611efb3e1c7c4878b2056419412f8f7c98c323c4b3d8c60a04f18b436d87890e061aec03f93d10ee223cc42e814105b6091cac88f6f1886052c01c834b06ba405a811d09720ee0c348444f73833e0d2a7b7c14702e53d7e36d965929cd09767af904b1ee609748134f5f9ebe095412f8f6e9ebf3d7c12c90229f0f40b47c3825f20d15a661b1836118655a5e1b0833898c3317c62d8c6318c25a4c2a75695ace650e2ac0cbed0b922fba6a6c741280a3534ac0569398be170c631508b8ba2422c6b956919f861c14254568f8b861802b43c5c30b8a35ba166c0b9018a0b32981c0f3039142660a481729a9b1dc447887490e824c0c3648d551a5a153c6a65097a12e1e2c84c5633829258caa1cc519287150a606996869b1b16e423294c528523632b46c22f066d5a2e026806aac57065409853a5ac5642524fac2b5045527264fa8a21003247c41b189c8a2cb033c8b25259a4b24e92b43c0c10599475e02091d6ad0b076c127567985b60bbab2dd65b1a8159ae1dd8038acbb596c694858b1a81596e2c49684acb30eec32b56579f861b6c316967d2c93008401b94e6ab6b048c0068878ab4303f40915577858e0a02ab8cad30b122b3a0a0d3d1028154f6a298908a9e30a8c12853d18db64c4a8aec69f0465050636d9679028214ec29e8511264216b284fc321063a066c0985095a13e16346725081a0c22fd20a0c14102964202845cd6907a635fa840c14105b61b6c9909570a0c359fcad0505d8dce47c280bc9a92cd627d4707c3572aed35ae952827a82831b6c99081409abf1d4c7074d0f89f64d7212dcdbb0b7d050612d966f2cf21b6c6b581410af236bcaba8d0f009e07e412790170db61e2428c96790d0a1934381871717ea357a80bc07b20d6405c0514d5f86f6399c156807b01265a2ca2493671abe173c2f39659144203526afc5190ada1ca4b4341419ad6096cb3796790d0a1b6c687807b010607b402781f91abe4314b3b906b029214840a0816f012607226afcd5f13e9407615586fea0271b24a774fe189a610a26b5d66f2cf21b6c3168657009e18bc23b80a3017e18b436d81f90f12092438186ba9aa731442e88c4e828305046a9816e9abf26a400c966b056a35aa6a9c18f0225353e2a593d09a1f195c686c73b05e1340e67693b72cad33b61a88361071918be31686db1f861afc0ed967c84b759bcb3c86850db618bc32b925d0f121c0c38b8c43198a008c051925901ce147c12d8daf2aea2fd470391a92cb223a42e788430b7216ec2328139198647c4809909f1aa6335e1a891a097eb0b64a1c425b806e008c0519259018202f428f945d04b6335c5fa86a1a3523b2c47485cf108616e42dd846502721a84ada965d2cb633561a991a08d4346a447488cf19aa311c68e8d1f0c521b243504cd5a35223a44678eab19da33547f08c3499af093c16c85af0e7e1d942f48ef11e2a1e2c82e8ac915d608bc54f4cc588e6129212dc51f004607b4a2e8083014602f406080e702de04e466b825b2abe592468185b908ca34346628d5f1a7a422a662c75506a246844238849108620a4466891310aa1e441c68d0f198a53c2687d0811c313436687915d1a19340e28f85e90b6a0f2c2ab856505d6418212dc7492352247447488f30b9e210c42e85b908ca330c8f8825b0f060e342f78d5323420cec681822f1879330e1b1836119da330ca9e8cc099af0b642d7873f0eca17a480d8ef106c21e2c80e8d4e998b08bc1334c4388fa3f0a5faccd718d5096e3a08c4306ae3314a0295770d92096c19d8bf498871d04b2b835123420ceca02869b1885406e80d9095071241a2b45d25d094950a62d79428a10317d476983891ddd41fe838907f0f164202835c521029241acb44d3190b7d41ae2dc85bb08fe0524874501da03a41ac1c491f0ad0f0dec7338767055a59b606a96678bce) (q (ReplayFast.packedGroup 6 0xd64a6c557d8e7a1cdc2b85579955216245525567ac462ac2aafc5d9027a1f94453551f86ba081418e550f88fa16e2a73c6e726d9527e28e8572a91f0c9c893547f86aa22daa1fc74106aa173499e543d864e4ad2a19c2c7285b1e6c1d454058e8217341ac9404a823014c81353f18afe425c3b84def9c3e1b2c6f753a5848a08dcad25179831a01f407a9178a6c30e840e05327831a0552985c0e309c50e5e0c88396906b038c15e84e3112620d2982c1890a86568296ac4bf28c54a96259854528c54826078805d033e4822946c07f05420352926c4b907661052919c43f258945c6126824903d21ae2877c189249942561d784351f8314ac1ed4ed988ba03c430196709d6318b435d4d6b8c66422a52ad0f102452946a3f8cec949f0b44a1f4a4b8b8a22da287c0fd0a1e1542521c019142928a635a847e94334d94ad24a03a98e256a4f2c2d105fd273e2e88954936b210c19b4995a1ca103a48fc5c30b124bc2331c06100be1cec39983208baf3abc32e8ede80ab265402a8a5500321a5450c4055a12a293c3a58769136a45c4501876d11de239c40b883700aa0abc2eb89cf291e429490381ed2b8e27922ebc74b0eda23cc42e88e9119e1b7c00c8a190d22292c31185d7251a1ba41c58a510f020d4485e89e503da08fc6b545d7a3e20d741b089e505c20d24116823f20ee294202ac01914321a445259095149e1d2c3b688e91176188c87780550bae52cc32282fb14a20f3451484f72221175e031805d04463b6202ad233003228643488a4b136a4254527874b22e21db447390b111de232440b8a030c46247c030805f00aa198c33284c1251a3ac437786e90f2229442e7854921be07b452182fb044a175c2a582b924ba48a47e04eb1a12a293c4da91711406006450c869114961d2c3b6923311de23243118663251a032c064806100ba0dfc758528d86ba4a341b089e4a51b0b841a486e9047e2942919d095149e1d2c8b887690eda523c477881700c2017411381ed065a3a8a903c2d106be0bfa877c01914321a4452589b5212a293c3a591710eda23a447788c91406188c37390ef291e198a877c6e70dbe43bc52891f106ba0d844f291c185c24c02877c6c51176233c9bb90ef20ed45c64da912b8f364d92877c1ed045a09ea4dad095149e006450c86911496188c3a589b50d9a543a86fc05f00c6146499c509791d2225c823509580321a2c50c508b8db24c12385c6df0e160a0217bc03d05ed0b0614582c08c5f1b4c3175089813a4b5283fc6c52c1d41de36295b29d431e7475050698d8a50ca833c6e1264d291e0cf8a469c8f036c723505b8dae50b2829c05722e1412e0bc912a9f0b05f47c2504980ea43ba7d8c0571f6140b632e880f03e540ae0bd95a0a0471d0ca8f50218e8622da80bc13902dd405616f82eea02707b43244f89a6161db27c3c1a90b8e17f2350c07d00f61a827bfc07b010212aa7bec12d1ebf15cc7f085709ebb04b41904ecbace659fa756c30d0e7d21fe1d9887e9be7024c254402580fa01fc06180c5251a00926f2c0e50145357e3a48d5e8d031a0439f4ddb837a05d26e7c5cf0c3536861b08ab29b1b16e42df85e5033203526bdd57d0b8617246d44d53aad6354a6b6d0952af10f1e1fe967482830f1c0a086db03fa4a941404d53a38200e26a6c7130951272605f93f08c6318c44e44d3d841a35da690c7652b39310e13f828105860942510c2011b9d0f1e34283c693530b649cc43c7878e15e436d8c43225a4c844d48a21003228642c18a1498870f1c36d8c432642381a621c6db26420f1c9e881412aea46a447488f31086217462195a51a420684676965c9a4356940b881392c5255ecb13965b1a1b08bc9a34c43a35223cc42e88e7216255d46d785790c5a14649f98bf5212a4e941b190bf0dce405c2e78fc318864d9c75682f09a0708bc1314cc3ac4215fc2c58d66995f176c9b84c618d9e1724a9143c7878e26f636d9320878f0f1c9e8814102e605d40c6949f13531b6ca0089bd07ee1c8c0a089a918c126f629d8739137931861fe967503f241ac86249a9a8021b6c31689a9137b1c8c29d86570a2e43124d4c72328020ff4b3a909921891c8e1f485150a7518be37986ba878f1a141e344798ec250f21e3c1410db611e4a08814127a20f1c31789bd143a557c23c95a50db632bcb4285af0f121c5c3818c6106ae05cc0ba8139034226a469e836119da481c42a872310865a5a4d4c9a920a532bead286db0cae18c465744798c5e0f1c51093d1028226f468183fb07ce56949e881410db61954919864b198602049b384952cee11bc2d782ed2cd209747c49157049a0cb405f80cf287207246f985e908f24052681c6db02824f441e3862f137a569432a864b139232be12787890e2e16bc12e4c619b4635b46d08d211b3235ec374822f09ba497482d49bdab4a31646358cb1195e0d843a886e90f1e244c42e8e1719d918be1e38a2102821b6c316878918c226f432b87030c5e020462149bd98c24f440a08ab11a0611dc4de4d039a0610041dd862f2cad340eb3486db0f120804ac8965705e605cc16c87030b6a437c1bd8f7c98c30b6c6a681412b223dbc36d87890c5a318468183e71a19353603e807f069d343620083bb0e063f0a681c6570e06310a630c2db2b2218b436d8039048e48cc35d4a1d943a) (ReplayFast.packedGroup 6 0xec47978f2d28ef1114037538b80ee51da94fc2231e4238ac1dbc257105e3cca12bc65d0982038c71590f724223cd478f9747086e223c436841708320ecc12b85411e620edc79b5245892a5582904c4b909663cc479980812411445634c86f09fb30a1c02c89050f9220b40e681d31156094c79286f12716445434c83412a95220e37884810d3211fa1dbc1790b6a3c7212bc3b31e620ebc7968011075a0a2c07184b300b61f2c3e491df1126236440f848109ce095c37886590cba3c8c1db8f370b624a7c790939527d63c921dbc0e309ce17c447c8f351e3e229471542578b8a0ecc1d783b7002e004407184b300b6389436384911106221c42888d70d4e095c419835114813e0e0cd8135025e156c00f8f35086e3ccc8698e2a9cc73e0c78f922f02123c740c18f2b0726584c7314f8382f23f7478e480fa35610c49688f2d08a2117c7978f830cba0ebc40792d11e5a03bc03b829500b2197446f84c1075e0bd49008f1f1e523f64795806d0862117c20b92451e655da601190d2aecf159cbb2c78b1e6d5d8e32e83af0982106a0f8c1d103e147ee8fd8576a7fb19b49fe576188861f4aabdc09102e9381e77d84331e1d363e7038d8f2af65d7e2c68b0eaebb29cc53b858914fd5d6e55597598d9e2c127a1c6cb154524ce7a18932aeaf36041b08d429faf3f5c668836b1a353f5e1b18361197d33067eb836306c23302baac55d0aaa1cfab4cd699186a0dac6234ccf999e0dac68c57538c461992ba8cc5f18c61624635574faaf22ac2ba6c7650ae13ed6ba68fb5090e3ccaba6c48909063cc2ba5c6830d2d5d260bd8545024d5d1e25985f9086e139aba2c02308515d0e07e9052880f014c203559d8906567434f888d10f611a2acec4832b395d060c0916d02795cfe8db84e2ae7b054472d573ba2ea3ec4b9cc01508295cde1a78197069136866d08ab4ae6b1b3c45b57338e761acc402573186c20d8c65e572f8b86171c59f572d95222a1c0d48a64ae57503406a5729821e0552b74c5c32dd15c9e10d8324ae4b14ac21a8af09b9b0d8c6e657238d9e099ab90c35906a22dc2b8fc16528495c761ab8359169d46ae077806ca23f14642bb4f958b9617346eb4a3b8a2254d2511c82904c914be286857f0a5d26063b7911f21551e963d28f9492ff25fc2e585cd0b8e288c8d58a3a92ff25fc2e485c312f646ac4c0571b87e23a12944c07b00fe4a22b8cc59f0a6d5c5e42e8cecae2701ec03f8880a517031406197129ea301fc03e928a9e933d247a8571580f601fc48e5713a3ee0dfab88c08100fe49b2b87c15b035d5c364368416a48b21cc7d451f780fe01f492248dd91ba47dc92350678dbe4d7a457c3f7115e419ab85c6c70b9a22dab84d70916f2170c5ba57098b8e172c6a05707806a147cb82c5bf2e075a6c2dc57019afe171c5c3553faa7e41a25dfcbb30b862efab7fc5c70b862eb2b7ed6fb047637c2b7dc03902a655ba2eec46f0bba16e2b7cc5c50b9a2de2b7bc23f05d2054c1a7527180fe02049384549847e1524b7ac27f01d20282afdc3612bf633b2b79c35b0b8e22dab78c3d920d142ee85d8644ac0f1664b0356ef8b9e4c72b76c0fd0312048a092c0fd02495bae3d888caadd3171457f56e7837a186ab72c7b711c95b8e4348860adc3127c97256df830e5682b6ec62327ed5b6e0798280ab631b14ad856d98e9e3e226e4cdc11b9236cab6bc589164942560229094adab1d8c19256d38db218cc35d56d1847e091c10144f98eb213e2a6bc35106be42ac1c5822d29ad5b3e0488280ac7758ec95356cd83de52cab65c55721c15b2618e832103365a0ca1d81309a070d4c681534fa69e4c52b63c23b069d494e0109252ad8b0d5c1c5544f854e0c24a2756c385ba0bb2b60c0ed03853b2e7658038ad7f11dc78856bd86d61d3c9fac9e527ea46a2b5dc3d30b925ae6365932a9ee706647b949e5841a279281ac291051a0a1481a56b381be038c74a556381fa05ecab14de580923792920d2410b1654fa44ad0470a1a22527e9c36b05a20cda317c6330c5d3d0eb598fd31e853a162888e84ad6f13ec25256b58de64b72b59c1611e85084e14982129faf34741b58cd29f5305f407087ca9f4b0a941284fa3898e10b27aac7450b9622da7a3cf4702be05647aa4f479e8e05847eb4f519ea23cba7ccc02300d13e5679a8f9902b63ea27c9cf9302b63e8a7a8cfa502b63e527a1cf5102b23d0a7e9c15f1fa55ac60188402ad5f040409156ad83ce0922b55c197068a4b0ab54c17d22795a9e0f091f8ad4b0efc2014fbb82fa3eeab51c74f0e9a3372ab0c4c52ac15a860428ab0ad3f05548dec01f23795a7601a801f0dae1b54201433985a20ce2b4dc19902a95a460ce81349e7f01dc03a8f3e9f0712dc2608f82a37b00d4201412182f646f4090515180ee0a1412a9150a0df40ec17c906eacff219c3df52bf81e24afab3dc7950c3d49860709260aceb462413681eaace307841508218aacb55940c7816eac570424b154e1d9c2237f42c48e1cacd713341e0842eacd34bb420b965b8022005c48256598ba22b8c0d48a74a50710dc941565787764c62b24c4c3096e17ea758c6d51d61590e3c3827aac431b7c13d560f88ee16faad9c2a9043d53562ee94d50b711ebe3d794b8ab3b12c427154038b06500aac8c7390b7616fc1e49318a9b3))))) (q (q (q (ReplayFast.packedGroup 6 0x480c79a854302465da43f04f99af1e3cccba48f991c565e449e58f1f00ca3c8c02c817705265e4c78d819d219e3cdabc9c0651e460164bc78f332e925e440bb82930f8a202c17c82150026414abc8d78f1e665d247ab8f2f00ca3c8c068807900ea02cc7988f1d078206540cb81991e363cac79b800f0a7e150c213844f1e695da644988f8a7975e3c799974900ca3c8c0bb818f031a06449e58f1aae930384a374f998cb23d5c7978e2b08a23d5c79780d1017a3e642144f579c563d5cbc6547188664a027abd78f1e663d5c78d81951e3a01d40bb80651e4601640c78f1f01c2066c7958293033a3cdc21890cea7973cac78e939d05260be49e55203a40638aa7abce2b1eae3cd4901c0bd28e13d5ea37978f1e66038490180651e465d247ab9768af1f38ac22f978d817a01b2bbcc1e704a15da617c8f2aa90b037ca37cf1f27ab00ec7154f5782ee066c0cb819f1e364e747ab8f36a71b558479552b78cee086a032c0bd019e38aca379779256e019471544198fc221cc20c52b7819e086401080bd2435019603286590ce219dc79c8f2f017a434479682f500763c7c95b84c1075e0384219938d082e3cac4378197033e43c49ce90ef1e6d019605e80cf00ca086a9c6c177052e13049c6854b1e6e066478e939d279701d4829538d9f6245dc03b80111e4a106c32c93eaa5c30bd410c521ba1aa38aa908c4d5085d04de0cd8136a4075d1c44987e0a40303cc90d50cb89620ec42344315808e0ebc07084b300b6223c449886d254a518c20b8f1b0a7e150432c8f3727d60674792807703a20a443d387cb01f60c5409b47a38042086a271c78b1e7100ee9708f2f09c63ce490884e31e721e8c79a803b0b2f12cc3828f32807703b48688f2d0b2e3c8c2718f392412480ca31803b10e23c6c8af920105ea432a970c45124d1432e86581cf041e088c908c7071e4d432e9088f208c17196483e8f3305423c9403b829b1e4e0aa479c8057050621e43fc81b381a6033c3c58f370bd217ac3058f1f071206ca83ec2a11e4a01dc14d8f2705523ce402b828301c612dc3e587c311b21f94378869f0f163cc479b85b51e3a4e74816c333027d003e0c3805705f200343e291951016004c10a400d801a003ca424a5580d238aa18ac17b02fa3c6c18a8f2a901b042cb404803872241f23d0c4491e65100635a85be824f018c0cf84d32746049c79380ef1c55049e09381f18b6a3cc2093c127068a16cc269819f2746035c151805700f212c43e587e303e23cd475b85571e5a4ebc21383b108d200dc108c69904a107c606b8057096201e405b87ff068a01fc2fc87a10366055c1c293cb25c24e3400f80350c663712093c05726ce3f849c88f31006a3cd49e581570f41001629f80f114aa084479784c7000a100432c97692195001602e8809101a200c878812702460be4002939d1e5601f4909819727463c8406a8f25053a07c47934401a8c2484c79042118a7e295407882950cba130410893d52ec6106c7988f2d075a131424a804d08023d04284421190de21c4878915f0246004c1084a558862112c2298f2f1e5a0ebc2609763205a21bc0098a54af17117c07880692f13012c790822323563c9aadac88f11161f6cada578788a201b2bc2c4510cee4e4c2145783803a020405c8f3100d2117c79984512d4e3cbabc0c05d01de0352bbfc17d051221e2bbecf1d065e0552bbdc077051e1f128f7c287051a3c9c8f78f249cfb132c73e539b877a4e6abbccf29061e3c6ab53d0d72d4d5dbe0bb817b02f23c6c78e855b021204c2b53c0e100b612c403c976f1e4e4824b53888f0f8a05fc0bd81791e6e3c6c78e81092e8e5dde8e68f34aedf5dbc79b92d1275e3cb407780e1096210f486a8f35003e4a0c447886d249a4a9429f8f1b2eeb0674098576fa5a24ebc07084b10bea1384447886d249a150421e8f34ad4f21b4926853f2d4e05ec0bc8f1b2c563c72b53d20900b601e425880e10f8621ec43c888b2d4e0384ba38f34ad4f45544038f2caa0f4e4432c86772a0d48261418285050e0a2c7928f232d4e3ce286bc4331e5a0134218806a89b712fc9048f368077165c791828701da016c3d190d11e6a3cb41d78f292422435c0368f210076117c0e782231e6612cc07192a509b621ac4388f1d1006457c10782f505f23cac0f88393271a3c922cbc4e31e720aa4338821b0042435a271c6e72ede3c6c2cb84e31e4d165e9688f2d0982480c3d18f3528c621c48af80ed241e01b486a8f210042165c14d868b0435165e79182950cba073c10a8f2905f20e6c795829d0322165a271c0ed21aa03b48688f2d2406130402e802300963c84bba8f230f4601b479a843108be518c799886b10da038c8c3888f09c6139c2408fb50be23cdc0c984cf26324a3434c93951e495dd611197630cba21c48af9460aedf03b4bb792b7a56e3ccabb7cf3901da063cbb78f2721ae007440780d30b2e5dce1cd8f28901f01748f391eb1e46203c792576f9e72130490180ed21a23cb41d7976f082a21b444784d9031e1e8c071930b1e6a139c7da85eb0be2070c79b85b502e5480e29f97731e36063c90157738a7e15142a58f351e6e229423086072692169abb8c0e309cd5dbe21b84331c563cd44528f2ca4570954915576d861e3ca2a22c29128895dae13582f0aac30c24794554b8766) (ReplayFast.packedGroup 6 0x151c34e90c283e7074c25781091e3a02b400f81f30cba20449c58873030a11ac79b83b3099e3cc211ac211002e3c9425780c1026a3cac33d8f2302123c74056802d098e48e42648f2f1e723cdc32e81852715084671597491e6600ec78f80df25823c9a00bc1351e56005c794830b1cc5005e257867b1e4601640848f1d00ea042c056801f016e1f243e287cb22da457c455886d0fc6084479c8235099a3cbc32e846b002e07cc94f8f27222a00ccbb5824a88d712bc060846a846b042478e8075015a12bc33d8f2300b202dc8b687cb0fc6084479c87c510da030407d801f00663cc411a8251065e491c79b84d31e5e19741d9846b882e38ac2188068846b3cc42578075015a01643e587e30d323f0c2578035003e11b423583b3076212047978f2d0886100a108c4af01f600cc26a84d709a23cbc79b8f31248e0ecc10841358cf63c8c02c81091e3a01d408580ad01f600cc1ae8183026a0c443d0916d103612bc26a84d709a21f2c7978f371e621f8c92383b3066608d4236481b826a043408593fd005a009c03280d50f4245b409a831102123c740c1835d0cf63c8c086810b01f600d401992af23f23cc440d91ef205a3c928fcc035026a4b348fc8f2f0622042478e8075015a060c33d8f2300b2042c086802d004e019406a92af0f961f8c1d986ff0d3211b2966c109021a16ea40dc0590d321ad440d8f24a55f4abc79b84bf1e5e4dc490852af80ca47e479784b31e664abc25c8f30a55f13fc28394410e7e15a42f451f98ace48423d0c1350622042478e81830cf63c8c02c8075021a042c0568035016e1e8479b91f9096612c47978f310ace19e4b3551f9826a042478e818300ea02b433d8f2300b20c4405b802d004e019425791f581aa3ccc0788e2a8f4312d425f8f2f0cf21e84a2b4311804e00b403280d72e9203542658f32826b009c01680651e7204d406b974901aa3ccc2649764846b1a648f78f24826b3ce40848f1d030619ec791805900ea02b409a82350f8a21b4188853f2ece3cbcbb191f51e5a10c4b458e2a86235d9411a8035255e3cbc79496910cf63c8c32e805902123c7403a80ad03061f248af835d021a042c00f803305ea0c44726821512061cfc79281cf253e51a47908f270c5a5b449de42358216042426184c1097a3cdc7978f3121f659aa09ac065046a1d843b18134846b3ce40848f1d03060d7433d8f2300b201d4086810b015a03ec019873f0c6647bc79281d306664b3411a869f1e624e348fc80b6a71b042c0848035004e00b403284af098612dc260847f1e6e3ccc79784eb21f6498a966c0fb103a47e68b6813ea3df0d2c128467baeda19ea108c46d065e084286bc033043519ee0198218815b02b41418033043202b433d8f39052e4e32340d0d71c5519ee0568283006647e2200c67b0d010e5e2908400815b3c8c1438f2700ca00b414180ad2f0238aa056c0271e4647bc799828d1e4a0a1c79382931e560a5479c80ad050603ec019806509ae3cdc9668383072e0dfc12882f505ca3c7c1c283910d6617d4b41831902423c6a966c2951e72134479884d71e6e009c8f78f33051a3c941438f2705263cac07d832f068a3c7492387ed0fc6201c79692d11c5547be14a8f3900ca132c8f7528da562491a8cfc065026129568cf803700422954901d15d08512956060841d14a9467e01b915d0855433e0bf90cea2bb114471551518892498a8a5c2e32a8a55327dacf230ce24faa18acf2f08623ed432c865d1e4611849ed8f351e420c5447c4fb59e5e0ebc2598431082e21b444788f89f633cb479783af0966016c04084312e92019426787071e723ec478f8e2b00ba03bcbc091e723d60a747918f251e5619740be970d2ef53ec626c8065007603cc23186072ee607227ccc4d500ca0a7cbc0801d11a53d5eba4805900763c7c23091551e5a09542198f37131a433a741c065123528e614f919e8f470a448ae425580763c7cb538f31099e020403282551e4e03bc8f387071e46197479c42558cb2049c87b8f2104463c8c036806b017e1e8a093c03b1e3e5dbc09392090cb200ec78f96a71e6212ccba4805b00ba095451c8f251d063ce432e93eb1e453a0e35a945284ab133c04084b32e92016c03280d504aa3c8c32e8f39250e0a947958f250712454212ac065251a0aa47928f3900ee0954ae64a3980ee095441641779f621052002c0050046434c01188d31e4e00ec78f80df07823cc403c83b91e5a3ccc7da84b102ee3cd42fc843904271384446887b100d05de01d8f1f01be5dbca838127a1ee3c82002cfe1000a19dc791400589a6109c2b38f1b0ac214fc7f0865900763c7c02e8065000a3ccc0bb97490cd219bc47e8f39052a3a0c00781271e3a3cacbc4807d068601a46e2914a824f3f8432c84d3084e14fc2b38f1b02f6084c795974927163a0c79281271e3905de0028f33096e05da109c2f91472084a002c4d3084e159c00281778fa63ce2002c03b1e3e3c6c0bd978b00090196715806508625e32032ce2b2f1e3ccc0bb84b11e6212d479b8f571e5e019479a844f2d9501960328f232f1e3ccc0bb84b51e6e067c795819d1e36064c78f8199273a3d5c79784b11e620f0425b8f392e9217e496687e1112613a424094c50de6179c9084177af1e3ccc0bb93cb1e3e3e64795819b032e067c78d939d1e6e)) (q (ReplayFast.packedGroup 6 0x3cdc799887304a904fe0868f39002e3c6c0c08075066a3cbc02b80ad1e4e521410787cb10e604fc26884d709963cc479b8f3304ab0ecc2a58681082904fe00b8f1b00ca04e40868f391e4e04d409f82f503663c8c17c8f2b005a009c06a8035003e514c1c1956b072e0d3a107c0171e3606cc791813f05f23cac17a8f27026a043479c8139066a3cbc01a801f004e00b403284af0972035479894530d6a0e0cab58804827f3c9c09a83351e5e04ec795813f09b638aa09fcf2702763caca42810d1e7206cc79180171e36060403a8139066a3cbc02b80ad01f6009c01680650f9246548af853f0a96151479b8f3509ae4a1ca298e7d22d20e5c79980f91e4a118412a8e4c827704d4a42810d1e72005c78d818100ea0cd47978057015a00cc09f87c30a0a04ec43d8f25065e094434c86b51e620ecc236413f866a3cbc013802d00ca12bc25991f4826b043479c81b31e46005c78d8181015a03ec15582a51e563c94199820f027d04360d98f23002e3c6c0c08075066a3cbc260810d06da0cd479781b31e46005c78d818101f60a6414e8f251e560ccc17c813511bd0db619a8f2f03663c8c32e80171e3603ec013802d00ca0db423580d72e92521411880d51e663c9c17c84c9098a3cac7948f371e620e4492188dc88d70cd479784c103663c8c00b8f1b030201d4235810d9e4e0434715446b802e3c6c0d98f2308d63ca417c8f2b06da3a0a235c3351e5e130400b8f1b030202b403a80fb20a50db619a8f2f098206cc791865d002e3c6c0c08075015a03ec17a905304630cd479780171e3603ec013802d00ca035cba480d51e6613242628f3724ae3cc20d9c033036608c4a4285271e4d08c609c81b306da00cc23582a1054e0a6c7928f2b1e4e08c4282446b8366435a1b6c3351e5e005c01984c11e720aa411082e50423148408941b3806606cc1539561043106ce1088f2b0ce211ac19a8f2f1e72130400b8f1b030201d405680fb232a151479a81b31e4e10f471541b3802e3c6c32c8f2b0ce23ce42358057066a3cbc2608181015a01d443c87f901f6465429f81b300661414792813b065e092412983351e5e130400b8f1b030201d402b80ad06c220ca09dc3351e5e005c78d8075030203ec05691950a8a3cd42a58f3700ae1f2442787c30fca3e141b6813b1e3e0e140ab92228a0b0cd479780171e3601d40c080fb015a46542a28f350a963cdc02b87c9109e1f0c3f2928f066648ec0ab8f85070a488c78f41b383020a6c83e8f2703663cca235c3351e5e3ce426080171e36060403a8057015a03ec17a82351e4e5214b3887c31e4a1f948164335866a38aa1dbc91b1e4d0cd6228801f00d50c6600b8f1b004e00b4032920b01ee3cac8f382f91e450c0e3ee8e4c846b0a6c01992e084630bd410e420f8fd6213c40f87e71016074c17c8231041e0ad491d4017802e07ce00f80bf243504d640487e5027d0436a42865d09320edc790401782123c74086810b006a005c19a8f2f026a061479b856721da10ba09ac02d004e019400b80d506323c7c18181f31e72480479384b7046a035c09a8f2b0cf63c8c0848f1d00ea11ac7ec4319866a3cbc0f98f39005a009c032801701aa00d418c84c3096e3cdc79985670a0a498a235c3351e5e005c01a865924050c660848f1d02f201d4056802d004e019400b80d501ae19ec79180590f96224c19a8f2f06323cc4085803508d61964b35842921f610c42248f3711f23cca235c67b1e4601640848f1d00ea02b4016802700ca005c06a80d7016e45b411a81351e5603ec1988902866b07cc79c8235005a009c032801701aa035c09a8f2b0cf63c8c02c81091e3a01d405680fb0cba13049ea8f1f02f202dc481916d06630bd4958813e86331194084810d0b7d07ce11a802d004e019400b80d5026a3cac33d8f23021204340858035066a11ac798833103e64abc39f86b32e663c9417a812d22a6202443d831883e70194084810b026a3cac19a839703e50cc603281090216043409a8f2b066a11ac79886590cf20cc4797446b8d621ad40f9873e866b005c09a8f2b021a042c9fe901c866308d4016802700ca005c06a80d7026a3cac33d8f2302123c7405680fb09720cc479b833502f251ba19ac075120659a417a8f828663016403a8185120602dc17a916d25190c6634c863308da48441d98f2e846b005c086810b006a08d4797915d11f908d6016802700ca005c06a81351e5619ec79182351e724a7c7938f2906160e44b094235802e043408593fd046a3c9437f87050d6a3ccc7988e2b00765a9c78f42358212042c09a8f2b045a0194402830b1e5107ce18c8804802f04d4795867b1e4601640848f1d00ea042c05680fb003e00b471280c1095e084400b8f2503e608d479785c11e7248e426b84d11e663cdc79881850d020ecc05b87c50f9645b443687e3248e04f4235924d08da119c19883350cb6197c34e45c1a53e3c9c794834f253508d633d8f230422005c79284af018201640848f1d00ea02b426984cd09aa3cdc7988f39030a1f2c3f188f52a9638aa0f9c109021a07cc79784d3099a17020f9c2351e6619ec7918211002e3c940e984af00b2042478e8075015a03ec71281f31e72135c2688f371e62061434083b3016e1f143e5890522da21b43f1865b0cbe491c09e924d08da119c19883350d3b) (q (ReplayFast.packedGroup 6 0x5c78d817b08a23ca40d88f23000a01dc03c80751e4a3cc478e90e126ce14fc32c800d001e3cac17a91a2800b11440d980051e6d06ce8cd8f332e9212dc00b8f1b00ae0194793920900763c7c0bd87cb115a11442fa922903663cc433f90e08367466c799968b275d06c622886772f0a4e4c1828a55078a10b4690821c80cb00ec78f978300ca06c479c4065a3363ccc01d8f1f00ca3e6410a8f2f2d4e3cc20d8d1ab25a23cb48cd8f3300763c7c2288f2f062a5a9c79b8fb11e61005e00b919b1e65005e00b803b1e3e06c40bf81791e6e3c742b38f2f2d4e07c20d8c03b1e3e01940d88f2701de5e0c0f9821503663ce479b84cf101d07ce01d8f1f1e625a9c0f98f2e8367173c0d88f2725a23cb401d8f1f2f0606cc26c801700ca085479c822108a2157c46983c11e6a1864bc28439180e5e24791422183623c9c9688f2d01de00ec78f831500d90856268829f2f01005e00b919e83e706c479380ef2f0d06c600b806503623cbc794845100da1044097806b0182158c183802311f906c60d88f2d039f013493341b380763c7c00b85f50bf25ddc79b41b18966482401d8f1f2e92005c21983af0366473479b85f5036106ce1d7843300763c7c25992092e923cd42fc81b19e52016c01d8f1f002e0194098812f22b614fc17a8f2b082a0e24437886d0ffe21343e281b125be01d40ab977c82ef05ec2a28176827f12cc21992208277118401d8f1f2d4e3cc4259843d00da455403581351e4e02fc0608f2d0042008c438886d051610cc10d88ab111e4c2c32c888282533cbc145803b1e3e12ccba481291e46095c32e8f2128c2204440588d910621bc415e88f724561a641298f2b1e4a455c1a082f082531184094883110da04d6259806d22aa01ac05f8f2d004210cc1d7821b0cb2105a094c03b1e3e0b0447b83851e563ca41849264824f11249b392b9078a1c3c35c410d8c5a195a07bc3b92ec102b607b8a38802f0cd4797810d1e3a005c25f84b903e23cda00bd46f025204d479c813f02763cdc0d98127002e3c6c05680fb2cbd04d600f81351e4e43e47154135866a3cbc1108f230cba04ec79b81290366049c00b8f1b015a4a7c0e781348253049c1108f2302763cdc0868f1d002e3c6c05680fb0b6a3cc403c812903e63ce41558f2b030e47820f9c129021a3c7409d8f370b6a3cc409382211e460cd479780171e3602b432e800f27b23cac34f82a31e4904a6069812702763cdc00b8f1b01f602acba494851e663c9c18c829f053204a479c8f250fb221ec118412784423c8c09d8f37066a3cbc0939749290a06cc7998f2701a60c6414f82991e723c9432e8e4d295608c2093c0171e36049c0e7c17b28dd049e1108f23066a3cbc0f98f2b024e0a7415182ab1e4e3c9479c807703a6197494f946c824f08d400b8f1b04423c8c0e78f2905ea07cc79583351e5e151479a813b1e6e019409383b709320852093c2f50a7e019432e820d1e7239f44018e2b1e66049c79341cf802e3c6c05680fb039d07ce00b8f1b04423c8c05680fb05f2073e0f981cf1e7204fc829421584aa3c820e7c2211e460cd479780171e36015c056865d046a1f14481880b253e085479381cf1e42483c715423582763cdc0868f1d00f207c2110c13b1e6e08841508f2505523ce403b80ad05363c9ca4280171e36015c1538f2b030e1f2c3f18231821a3c7419a8f2f0b6a23b47984221821a3c740888035003e009c01680330432086c3358dc4841f17ac27041b3804e00b403280d72e9203542648f32827700cc09d8f2303660a9c970813b1e4606cc15380171e36062419a8f2f0a96043478e8111021e02b407d803321de1f84439820f232a01dc03c80111e4a3cc420d83450cb24c7c11086b7062e1cfa107c033046106ce09d8f2300663cac0d9820f290a3c9c14d82318462196410d420f9e560cd479780fb002e3c6c0d990ef0fb604ec79181890a96015c05691952ef63c94150813f09c506ce09d8f23046a3c9ca4282f5002e3c6c0c483350b9e043478e81110066087410c8e4b0c1504ee00b8f1b02760be41818f2a827706cc79383351e5e04ec79c865d041e005c78d81890a9602b407d8231001a4652181c1b31e4e0cd4797813b1e721974107806505ea246c794420f866a3cbc00b8f1b01f60a6414e8f251e560be418190ee827706cc793829f027604fe0868f1d006601dc03c8f25027e3cc209dc1b31e4e0a7c188813a8367005c78d8189066a3cbc2a580ad01f65214715803b1e3e083c79c9175006601dc03c8f251e6206cc198c6b51f49083ea4280171e36062419a8f2f0a9602b432e929f026906ce0868f1d066a3cbc00b8f1b01f60cbc1a28f2b05f243bc42592de827f1ad40a982508277005c78d80ad03120cd4797854b01f645d209ad2ed2cb6106a086c10d1e720cd4797859702763cac1078f27026a0194a4280171e36060403a8057015a03ec3e187e5066201d40d98f23002e3c6c0c0820f1e4e521409f865909323c8419a8f2f015a03ec8ca85451e6a095687b8e2a8277083c79381b31e46005c78d82f90275083e0868f3903663c8c00b8f1b030201d419a8f2f015a03ec013802d00ca0a7c188820f01aa03dc79984b31e52353c8298f3705ea0be44018f2a841f043479c80171e36060403a83351e5e015c05684af09a2135c26587cb1e62) (ReplayFast.packedGroup 6 0x50aa94dc1a919d94a5694683612e114a3e85893c8a48f1464923528dae02172c2e18b8aa4ff2c8c3628b269f633ec43b85247a48e16e2933c5db21f549962e794cca4af04e48d0428f85260a3c81850e5a1ca2c9a923c51926e24b5c2b7524386c244f291dc7370e7a5de209bc10b026d48e61b591a4a46f0dac8974387870e4bc2894c17922514076365901c9e6f1d4479b454f8afa153a007c0e1001d48ae0709746a447170ca8b522188e65c1a681c6c91a05486e3a59752a42312dc985506b806641aa904c59f107d480e2e392f2a40312e4a5050cb8906432a8ffc79d2dcd47e62599470a26709bc89951f58dba5ada8f7c2c72c41479e2a092d4804b00c401251e18dbe55da8cfc795278d466e36996b49e7f01cc79f519581d65b82830c2d920c14586362962c9b1b14646c6515f8da659f23adc75b27a541ae00f906a804b0074012515d86a25a5a791cf232c39454e171954ca2830ee41e1853a9233438448c84a89d7f1ae435f84d51d7d44fe07392e4820b039c082512981b25c3a88cc1812d5d3be602883bb0936100a732c1972745381e39a8e648a4f149c7038437086a3be2293c5271dea10e478151158b421e5430b50fb8f3253ea78ac7971e2943e6153821ea1df46c432450e5a9462baa86bc5c507b216249a750a38e821ea49f788bd0e4a50c2459c58d177e22c445988bb11d6516ca18487790ee428a7d2c83b05fd27963ac89e48aa30f5c44a450f83b63e9208bc50d0e9a16242e1876b123e23a447388f1112e226c45a852f208e154428785fb008a05ec08b80e10fa248da861c09101f142e68ff80b68a9f170c2a7508182821a5a83ec21703d540b62d08536a03b1724a8850138e824cf27ecc62309f13ed63a186230d964394a184fb1a36633b27cfc79929f93e662c596ba9f0b144c7c1d52724a117063cd85c09eaf0ffc202805109513ce636286cd18d13cde31494209e6b05fcb544f339b1a11ecb364f3186b602142e690b904d13cbe3a187451b653cb628c873e9e5718cc31b82509e5316a428085aa9e4f1b3cb794f258d220502791cf230b0a5892791caf10afe2bca790d2db2b2a2c3a78fc62b2a693c7618f8321054e005a78dc32925693c5619582ed0e6e1dea77bc6230d013bce16c90809d0744a417f4e7d8b8e2d4a086c6d50219398e16888e29c9b146498e48c7918e13e2715c79706565062712c57b26e5388e02083db2cfe02226fdc6210e4a3e7c35d4dbb85421ce4b074da186c254dc3b8913d11e617bcb8b4d4f8e5a585266ac583297133361b091a498b3446ca164c09a46a49b22adc55b2c55301e16c873e977f1714aa34b198556067c0b88b1909ae2efc2f485b302960e0c603866717e9301e26b940f20392efe58c879d22312c66155819f02e2052c1bf4a5582f606ba51cc6c52c3d2636079936084af18b415086e1021a416c0ed804f04de095a48dc7972bf9241633895b2920723dc5a68351169523de1ab835316dd23d61ad835518b114c63a2853086fb0df44b541d9897a076246ecef9090a3bda469c8d311ba304a476d2bb084d237e05f929491bb4f9c46983d31811234e71193e6814b039c05240af8b1e227c45088690ffa105405a80af035d220e25d85f30bb121c693091612491213e0278172909b2794b7584f890970b644d495f090671e4c8a04831a62207f4265481fa57610aa40dc79926d1204665d8ccc901f1b5c779480b806e092412782a50c2520262c493ee900b18ec1504803808203640ad93a702791f96019801f0405012e025806a8fbb0d549f747a18db208fc13f46b38dba4c82358c6f31ad51a7637b927e8d030f64207467f83f64d0a33dd6d71625133e04084cf2781197e0c696c08cb7196c5948b170af62c8232dc65b16322c3a32dc589259d182e57f8b030b122c2a2e0c2c70749165e78a8f170f163bc2293ce071e091416039828504b220b2271c6d31f865a9435c417780c205da26dc5130e924d5c29d8579079a54fa265c6e30cad13063738eb089331f4408c44718af24d5a236c22f05a20dac1a9833688d733541b58139264644f2224c3631c1d105e2bf8332876f1cdc39a853b072f0bc41b6c3cd20250cd63438140866714341ec85c90a590c6698d96171ee636ea18bc3eb0b590c561ab90228623007cabf43078db208fc35f4303861a0e541c042c180720af631d824705410aa6a939342854311dc951429b83f60bc212bc09f017e03ac888824a84ab2efc2e585c71bf508d63c384a5095603ac04f42318dca564a110c2ab2789004606f8010842b36841b1836b159107ce24b935d004653220f8c0e1255507661d893a8836711c40d8c6d725b905de0ec939a827f160c2c48d7c82770ee421341358cde4efa094d5970d2d0196175939a800b0014715403b853251e200bd13f0435004614587c4800b001479c80111e5e11443e9802300d500460028f3900ca3c9c904919b1e665d2401d8f1f002e3c6c0bd80570966003c79a84612d1643dc7968f21086600443e2886d026a04fc79182231ead004603b898d1e4a088c7da400f896605ec21b8545001e0044b9d400580ca3c9c904919b1e665d2401d8f1f002e3c6c0bd8057096e001479781291e6a5d1c2a295b482533cbc8cd8f3302763c8c94f8128801f10dc0bb4005a3363ccc25b80651e4e4824ba4803b1e3e)))) (q (q (ReplayFast.packedGroup 6 0x6e00d89288177173ca48405d8f3a461200dc01b128d00ae2e791fe80532654178401b838e00a400d80cd00564c4ca4495d7019a03242f4930c8053006c01485a9003600a41be894100aa018c02e896b124625444aa874d0b8e0fc41e6846309b2273c88640619d1a3b9c2fa8ee28053250400d80550862032405d806300be017429f80290e52070c2bc90df01960bc40f6826b00c2082449a896b124625443a7876f022a23bc40b845b044e3c0c73782bb0b8e443215dc17f097e0aea104c72900ba116c74a406180c6018402f805d04123a647488e611d0e12d44f680fd057724d410684188413018c030805f00ba17d40708f071ce63af448a8935096605ec07e820922e909ae4a080290e52437c05d801b0192070c02a806108b60aec135876128f50aee7d78f9b0bea3eb2135c06300be447a065c06300be52ea014c1c7291e24e400d80c90a32250405d81c305b60aec2bc85590e7e25ac9a19679038e173c89e835d25fa50b40e380cb00520e7413586ad049524e62e782bb0af225ac49c90b31269256e1ae906e9283256c0d0801b00aa25ac4a88e690b9e273c4a089350a32257a734c749123d381e9b495a492b7006c4a0815712b616a42bc8e069c971e2c17f4395872a1e221b4c2d104120da417f4e0792d6381c49a495f80c6017c2bb93b50ec224e4b5e895e9c0f018c02f947d0a3224e4b5e90b312be173c725495b803601544ad82bb80361ca4a4b87610862018402e895128f60aec75d495b838e0e144e7896b12a2045c4aa4941a91e071a00dc1c70f3a4d9400d402792820bc200dc1c70f3a1e249a5801b0052080c01580cd2912009c4ad82f126861cf4b8249658e9217348d642f99ce20be4778495b838e02ec00d8ddb0a9a1acc05149418e7a14da497c85d1c1d071e4a38695038e24a44a0896b065a0b648d488e711e642c442e895b2276383c2e7892f0dbe39a44aa94bf2871256e0e3896b1c0e256c49491a911ce42c447488cf11760cb416c894106ba0d84a42893912be4bf473a892f047e259436293889cd325aca01932100a9381e3488946943712cc20a4a0390f648024cac73d0a75262e1e69362929b0d4480947af813a1b9414046638d96435a1f8c57f0f5e172ca50431b8d96188c4ca41c7928e0c6c4a881c71cfe262c4b58947063625441e683f107d6256c4a694c712be251c4c5896b063625440e3866312aa167c030805f1f9624d4a8096388cc7167c942933729265c6c4a683cd1406257a0e3c31b12a2251caeb80c90176072402a898b12d625044aa8cd511d2198c4218935038e05bcb3c813919ae24e20e3c0551282248c0d481c68637262c4b589471282018402f8e0714360d7418d83631269286e02a8a1b12aa15fca5c88e7216239a489d4a1b8b32286a703d37b0cc7017c030831b06ba198c7038bf5280625520e3c05d038e3a329bdc9351282032c064805d07020d8c76d4e6980c6017c02e8e690a963b7a7e5c9410196032417a836307023f2a837c2db2bd93f36a0a853a9f97017c7e68fcb0a8a41c250dd5a90e51262ea3989410196032434a838120de1a241b1801900c2286c9bd898a9f9b018c030805f1f9941be34a94e49f9b41bc7e654c983523892a60d6d125f952ae3cc85010e39528e4078739263952862bf9046a90b018402f832d05b25b52a3cc51307d614eaa38c1b92c6d4f260a59471264a4f24b0b54718e7a4f9c123834ea8df08fc992834d0e760b840cf917d211551b639f83472d594fbe2e393eea8d30d4c1aa8b5ca8c3014c963545b86a60d545a746bf8d721afc15296aca4770a8c91d544198660d6c5af543189de13fcb9553f58182028a7d3c35f27e93256aef8c950afe322a7accf5902be056c7d34f59800a05647ac536f80fa4dba20cc419024546de3a187451c01022e258848509c246dc0455065a15a14ea831d0650a8a418a765c351235934866908ecaa8431cfc9f3c5210a3e00e294fc739253d307e2bf8589183d4f561b1835923054f4e25b84e6a797187c0c98616a79311f4ab553c78b8a54aa7eac5070e393ef60e9828d04653eee36c863b047a1aea7dbcfb7030205ec0c38fd49f6f3edc0bc81831f793ede7dd8fb6a35b1d048d64a2989a228a2760c07f1d810d0e0cb83432e5136ae6d58dd707ae379a9e2d1112b0e4c729d3d3a708524d9c2f253c18b9a17245cb53af8a3215c29d4c7350b752ea6a6f85cb0b922ea29d3c63908fa1b029cec35b18992af655d8ac70afe2af29c9c37b2ad60ada756d6731d594e36063847b0b7a16fc94387390d814ace0cd818f256645928c4d18905e54e2eb3c912706f54dceb9480c9244259da9b0c3df198947b68488afc9ed701dc0398f6a9bd748048f6924c89bf12a426f84a4990f321c6f586cf1955321e36686cb190d4d76ae88cab0d92387a9a7c62328614cf6476868283d708f431d81ea9d073a0c1c6531f845a0cea950c35f254258fa985c7432b614bce66886cb19914bb6b3980390c7650ea851c6cb21454b8600e96b0a5bf0d8496d5223a982488a96dc38d236746cc8d452d584721af2967c73b0e724b360968112a5831bf496e513786c644da902d20525630d841b58b60a55f19a49564dcf8342373a955c5c729b54a7e0898634916334d42e38b728b0f06a4a6c45319eaa22c43a283d309ba161c298860102c2) (q (ReplayFast.packedGroup 6 0x33641a985c52045105e0158d8f0ede00ac4e784170add2f7e3b888e7216223a44218dc1247236f428c846b18e9105e57b90b30b9e1dc44748423112e1e6c9b287890dba35ec601841718dd15be3b7802b139e1d3c6958d251a5215bc5ef835d1a4d2f7e3cd943318922facaf089951a5a478c691456f9a5234940d0891f0b9e17442b749cf80561dbc6708cb519b6339466f87710b8623a45ef835d180630dca1981a1139d300e1a99022939f1d2466f8cdb123e173c2e889ce97bf339466f913d2806173c4e7c42319b900ae3b7879b037a00ac40d8ab717be273c2bc861f09f64e8a5efc74f037a0d741b594331a5650c469649cf903606f489e85cf1d423e7c2798f4d261900ae3b78bdf0e9e273c1b58c030af200aa601caf706d60b443a781bd2166173c7cf879b26d2300c6028db72bc215346374c038f364da43a08c0312d636b4af0854d18d9300e6018c0b0b923e449b28bce939f06f43cd8d2b19c60d74a198c4917d657844e74ce39a4a50540de8771227a23a42e788851d423e7c26c8d230d960f642e495f309252f7e3b781bd0f3633843a48d6906ba50cc61b8bdf2bc24da46714d698e92336c0de94672822173c4b58a4f9f3e33624afc47d0d711dbe55b895f1596293c3b78adc9acf0ce4473476f8ede15e489691ec8edf0b443b78fb111d20684421901722b9293e55b8acb1b9a257c83d8add02ae41242bc941892bf2adc3a78dcd12be3ca4a39947b2aea35a4859876b2806173c4748d671086293c9b8547b82ae363c824547386a255d46b490b32806173c2118d669e53257c55b8af720f63ca2824c2d10ede42cc1b98fb11f4223a447984c3108621747e9915d23860a148244f298f324da456e8af11e524584b134f298f320b443b790b31f6223a42e781a11086298430d915d1e5250de09c8caea0f71e6483d495f9b9a2adc695943712be349e694913d2806173c2b7cd27084714649b892d90b5e3f742ba856f08464d9aa1bc7990e9e4da4696936528633124af08beaa85f02740b8433986d642c4420912f0b9e0ce4a10c1391359412606f9048a8334e4c29b51a78f3a469a923c5791ada337465785db2592491c96b83c10ae950562bc802b2cb950462bc8d6d005700aca3346fd8df61bf406a4dcd9b9a331c6e6836b1a214fb63a193f6a7cf4aec47e5121859644829e4c1ef1139381e9b28e06a787171c8d653b580a63af283dd365127141d62888956a0e72dc42e38d289ef314ec01485170a2a07ec0fa803898f35c8463c8d108ce319c433396c89eef030406881c09eeb3de4710ce21090a120c7ba4e21a0e612247bb401b8036388424184891c793de67bc907b090e41d29d1c0270a7a14dc0299436927324e4688835718914e6e7ee956480ab0154192533d8e721cf499e53938e7a5722832c1bf0c3d006600c90649d830064760536f80324dba9c6c01928414dee00c93e6a53f006494f4d2180323482976c01925d94c5600c938c9d5b0064756531180324e4a75fc0191d7d3cce00c8f329ccb00647324c0980323022418c0191061133e00c84ce8c6b006431a49578032255a425c0191095316600c8c588d3b006434e517b803245ea974c0192735019600c8064a5870064a0840ad803202b2110c01904414a1e00c96fc9b8b00646e2523580325bea90ec0192621482e00c972a9be300646f85179803245e26c6c0191b19354e00c8d52a04f00648135061803241828ffc0192d29288600c8a209de70064779437180320dc28f5c019294d47a600c9676878f00641e344ed803213b28e3c0192cc1461600c967289d70064275511f803255aa88dc0192add0f8e00c83e2a21b0064a1750df803247aa86bc0192785431600c93a2a15b00648e3508b803247a27e5c01925d13ebe00c92869f5b00649054f9b8032487277ac01922353b9e00c90c481ab006406a44f1803213c201cc01900713af600c90ac9d33233c4624e878a9a39ce40d95a49cdf0f645774e698576422a730d71d17060d6c62d4d2f87b22e5263ad36518e926d64da88e898f30d441aa8b8298e3172c2e48b94882f31e4636841718e1290e2e585c31731285696185bc93db140c63949cfa6d234b24cac5c907b2198c392872727da103a4b5d01d2629257eb2e8d2e92ab11948cd4951a3361a5a4a3c6e5013a09fa4a0c74f235924e61a9835118b524d6316880f0e06478a160c3f90581091600c960f02a211dc36991f5222213fca18869d048a1af2494c0192c1e054c98e84770da60d1460486bd250e13fc491c08f0951245611f9543060d23760279342901b135c8dd479780320aa4289814b2792583cb01472988ee0a84b5585bc8d5b07b49a145a380324f9ca8780388ad74d0c16d814b2d7e213c992957e85830064201960f02a60b0220cc3bb08050df615d873e864706a457a42bb803248d20e3c67f038d09ae1ec8d6484131b4c38e41c780323c0498d823b27cd04561f28534819b15ac3b1842e80bf006404e87af05860b249c0817326de13bc237823080ab2034098401b91ba38e200cc1c700360cac00d8055019a00647ad8a428033006402f40639d66197477a405f80360c8c2e780cd00aa018c02f8a150eba447a066c055038e006c3cb941912a901564a380cd00aa006c2e88322819b006c2d181c700361e5c065c77b0e6e0bba064c3af07b5) (ReplayFast.packedGroup 6 0x58ccaa95501a5660e9c0cf8576a9fb0d4c54f54fb806a146c95354f98e7a58eaa72d1e905dd537e0cf819b0ae9316605f80bd018206e41c18c58a9bb045c68b4c33a9ba0d5c1a88c32a9bb32cc1a98c3496d32da42e385cd19d1536ea6e85cb0b922e129f8cabb0b9629a25b3d3f119de171c5b345f78f0617da9e3d3c71822171c59e54cd8b9617245d14b89822e2e22a5fcaeb153e11b456454b985b643ac97d8348a94f3ce4a858d9ca94354ccaa84b6996ca17145b45497aaaa2ef26ffd5cb191a1b246ff4d259a4a339c2e68b669a4b172c2e48b64967f2cfc2e58d249beb35d42e68b8c97d75bfc5f58df4a82b5054b978c18982b06a48e24b45968a173460a5493978217346f354918b9a54e2a42c6cf0d8e32b2a3dd06504f551ce0fc8ebc8a2f1c8c01385370a2e3b9aa2dcc651b3a11b468d545586b63192a1bcd510b8a34daa19c7490f1d50c615a95c2a82b172c2e18b40a8230d6c1ac8bcca3b347643c753f18b96540a9d4d37b029e16fa9d3c35506a62cd29bcc35106ae314a983c37b1fae41c2839c58b1621193e3279072a5533ddc30c5247812a12a28c1c04f02e93df628e8f7ca2e30f349f8515da6f616e2717ce2f1bc217246fb4b3f981e173459f4d258b922cf2371c6e32c99307e60f8d24a22f16242bf8ddca16f5cb43008a90827f04fc6c4857f1afd3df63b28f7c964b29ec0d48b24a12706a4b32507b96b21b3c5d250738a661cfa832d4e104f941262e88f86a02f36fc2f44f9189fe13bc06a4de9a9d2379c6408de90dd218a49c486a3045e34da63acc7516353d361ab835916ad021653c8b05010a2aaa798cb130afe2c72794c5c91749398e63283531a3538be2e185c51bad372e63383531a39372636586c51bd9371e88b965299b3336452e4ce3964616245884a4b8d96292a41ac23f29f10d961b288349207240c671835506b6311a6e0c0370046080a6dec5cd1ba936de28885769b6717246fa4db18a32599a6d3d1710d7935ee9a4969f135935a619385c09acf170c2e48c109a5b02f4ad34b7786b22dda695c5130e7d34a675e8dc49a4f470c6c94d25982e160c60c437586ea0ddc06a431d863a0c841ba92a89a47014c9a14d118dbe0a02672c5e9033216fa047c4a90b72023c9bd4ce386b2240a670d45508fd337e5398b152e162bfa278c4f120ca035266cd30728f9045e2e8811699871b3c7984c77856a470a2efc61f0c36177c2784c758afe2c42638c2e1069658ac192421182920842624c51322a614ec1f983eb07c200e46e2863320d5302e2e285c31ba930169bd884a97d75bfc2e58bb897bf517ca9095c2973b0d647aa4b998a36255a5b1c35d1bf5290e5218b63172d2e5663893c11b492e0e04b840296e30dc46f8414785b619fc99281471cd12d3e0a582db20de071c0cf82b68e37027423b909904621c2438d8fbb0c261ebc34dc1fb007111ae0158afc882f53348d0402b8056105c55b846b08e21dc4473869b169e0d5419c4b4f8d361dc44748d2b169e41cc3b7912b18912d3e3b888e9225631243b786b30b9a348a527c3cd13db164c99b469b8ee2239c5b8912b28b60ce2235cab7082e1e6c015846b1c5e2b2c34d8dc916c61d0452787410b124d4c601947f13da1b2c6d4469b9c5e2b2c2bc869b2782172c6d292671e45293e9a98355108651fc8d08fd30d961b1409c822d1b4a36ec6db469b8e824d4c4e7947e88d72adc3a7841700561dc447488e7108642c441b846b15960dac16890b306aa45147d082ff0b9e46847e9811f0272293c34d8b4f16c7290c2e38db0969f074c26185cf0e9e1d043ee8c030d8a51143118e630a1616ea34dc84306aa3f4c11691a102721b9c6d98dc11eaa48e434d8dbd1b8e146431793a9274e15da527c77111d2210c1aa8fd3045a468409c82d111ce20dc3a7836b05fe081485985cf21621d0452793710b7a16ec870850b0e6a1ce473190b70c4618946e586d31bf5293e1aa8db31eaa273e36192308edf0d6c811446b8ee223a43cd8b9b16e24d945cb884328b62d3c8d08fd3045e408c09c822d173a36ec63844178056373463c8417156e1dbc2358add139e0c8c96d49cf97324b6c2f9946688d731e43b88d6708d51dbe55b8c791b9a1dbc56e87990af24b6c0d095a90c351dbe63c877111ce0ce456544178056105c3b78d8f0af231e46e689cf149e2e0c5b18d651986172c80986cb24ce358a5b1c57925b606842978b631b4a1b2c9e0901296c715e496d81a10a5e15fc2e590130d962d8c6d34b839b6615fc6de8b63a86e46849bc8844949f15e45cb8b9b17064b6c0d0852f172a31c42b7452f8f3214ba4e7c79918f21d046958d251a222dc42e589cf0342404c365852f1a45273e89b91830b9e1b2c87d8d228edf105c0158cdb0afe491a2b7c6cb202511ae63c8d1116e2526c6944417805611ac20b452f89f6187a235c74f18f237343b8913d228a23a447388f30986210c44b883710ba2b2c16891a11fa60c0417f807502020a3456e9499238629bc5788e5302ba056429744179b9a338465a8b63198e336c3a4913d0b963ec42e787dd034206a43658a4f19bd00ae3b7802b082e11ac57a8579225a424a235c79b0ade273c5ef877111d2210c3cd93690a2644ac23584db18ed273e695879b26d2136c696456f8ee223a43cd8ce1196a337c8959123186e))) (q (ReplayFast.packedGroup 6 0x1dc447488f3104a217455f8a9b06ae1b2415a91c51f3a54dc560947514d24fc4b858165157209a40f688ae957f018455a876928ea29a41ac8abf2cde2b0255fca690dbe1b146fc9321157d51d60308769065a51d47928ac0a8eb1b14312967f299d508e0a084f728e94fbe025964e94433f34a0083e914414e2e28589c4879701b4a2e95ac80c30f2c4de8060a60f1e6436d8bdf1545403e3598a8a80c34fbc9838769065a0f2c9c5966f0e9e1dac47481c5284601842d795f1201d01863a7876b11d21d041ac970b038a23cc42e88f1116a1da4196963928622aa455181a91f0e171c45785cf0c02012c26c8060ac731d3c3b588f310ba5cb4a6c5423a7164fbc3b483cb2cde1d3c3b588f310ba508c2248a66a8471d3c3b588f310ba5cb4a118b34a7df1da41e5938b2cde26f49f74f37841a3cda9f7c74f27de29b2af8c1a915522c3c3648b9ca7df58e454f86c927dd516e1f491e8a7170f2c3b48141260f1a441e5c74f0ed20cb4af8876b11d2210c1e596792cda516a1e5c54d2be20f2c573874f0ed21dac479885d065a52b4b3c95771fae0e328a4d1492ce24bf21e5d5f12d2a0f2c3a7876b11d2210cad2966c87971534af8874f0ed21dacb4a938b2d3e23a442188f310ba5a94b5381fb065a0bbc39d87370e7a1a849cd930729ca16bc22a844d079615dc2da9640ad4f1da419685a9260d5a9636f94d715a95a7e3b4960cad2f49749c9ce79204e08c29c5c769065a3f349c996790a6e4e2c8aa8fd71db55776ae382db2bb9518617994611f995a56af88ae6ad2307bc6255683879a4d22b3fc1ed05e557c63b4832d0e9e57c41794df98b8e54da6eccdd90b8a37e25efc4fb17bd59f639b94f8acef0d441ab8c4aace731741a98d12a7df4fbc572566d9556530c56a566991be3f2ab33c1ed079a189a5ddc5cb177559861ac835716a52d7e1ac835116bd597e1ac83571691570636496f28997509c41884cb0e760a6a29ac42b078614d2a87c73d2b810536016814ca2431b748904147a3ee051a015c7690055071e4f881c68f2f50043cb49958b1226527eac7991fa94f4e07193d29f4f1d2c7d3400d81660032941c0e125050f1e1e38f95a8023e5291dd4012a1d44763ce911c8a2f500428b48f786b623da835c03520d546de3a091b686830d0491d4137862604daaf4c5152bd152362e1948ca61f170c98756198e861ea2426c75910995676258959c8a0b036c28248098b862022aafc1012e8141860c2955e9e671ce483048838a323cca058c17f11050036058800caadb037cbbf41f182fe07c291ad56d2469152636c85489e633cc4598528389664a0a418c9e710614a1eab692869be355b46f84a2194420bca313c9472c3242221e7c3cf0c4e1902b2ed0e50d8a52b653c94ad15cd4e761ad8c9096eb2dd41aa939c96eb2dd41a98b529c6f38dc1ad835316fd58b61aa8b489c6f315c1aa8b5a96ef38dc5bb962ca4834904393951cacb70d5c1a88a9cac9b2b842c58adcac7f58fc62f83531a2958fe1ab8351189958beb17835906a229aab1dd6252c7329b41ad8a9eac6f2d841ad8c34996732cc1aa8b60ac5f29b41aa8ac8ac5b38dc68b5047a08e313a1e3d401078d58961ab835914cd588662f835b170d587eb0f8b8506b63172b0fc35706b22d42634d61f18d20d6c5c8561f86ae0d645ad561d959e15fc5685615ac2a344c1aa8b849a3f587468f8355172158761ac835116fd58561ac835116e5580e1eb83d515fd53ae14d94eaabfb1d8420f85110b2a4a9aafacfd70d9a5a62af9d5b313892af63b485792c5e2af430b83632b5116162c28ae286db0db47e645258e8218949dc85250e6157c60f695d8abbf5004a85c0292a160bc29f9d3f30a32255aaedcdf90b8e2ec2ae8c1ed2bb5573639e95e92b81572e67885c319fd572664f85c319195706a4e91e8ab6b15e430f865aaaab171c5815497aaaa525c2e68de2ab670fccad8cebd2e314e9e9d38b3906b62f2aad3cbb906b6327aacad59516f60d6c629559586a60d545ab5593991a0d6c5d65577aaee2dec1ac8d1aab0f2aac1a98ad4aaef0d441aa8b8c964757d4591556f9646171c53c556b9622172c53c554383f24fea6b3cd671832171460755179fba545aa39c3eb1ef13e560148df78a760804a394bbb8b9229c25d7cbaf0b86172c5dd4baf9bee171c5d74f29aa863e547945565aaca2ec42e48ba6aacb172c2e68dd8aac32d0c2e68c12aaa733ac2e68b6aaaa31d343a78cf8aa9b2b041b18ae6a2fb065c8be53a5a5fa5cdc1c041439cb64bf40a193a501a9552e421885d29ad551e10a9070aa8b534c709511b82a2446c2de873d1ee5446e0a885bea0cb1b7c83291ee829b00d400f8df1223608dc0a680d49b973dcc15b4c559b960d5c1a88c54888315c42208576a6f3350c2e48d369cc74de473154cd9b26170c6c04dbda99a36f26d9c5010f32167c88e94189817302c6d98dde9b7b36f45d655439f2a2ebaa2acf4d28aa2e32a9cd53916b20d5462a553986b60d4c5be5411a8222cec1ab8b34aa6b54d45ac8357171d54d61ac835b18cd33ce680858919e554ce0a995c0aa5700dc011820305e1548628c93710b724b5ca8bd4c50ae954461a182eeaa1f3f34177950b87e60f848f454bfa97e2ad2a83c5c91ae933bea838ce90b9233baa83c5c50b86339aa81cdb10a32) (q (ReplayFast.packedGroup 6 0xcac17585ab0f3619b4a47925d14ee4d2c34b4a77852a16ac3cd868514ee11ac04f80a70a4e19bc890466da91e07f434b929903f607d492e936d0cda199c98752998f3611ac94c925d0a4e19bc9b64b2795f629bc5508afd06b62c9a53bc2950b563c8c342846b04061f94293867311da438c068850b02aa1e9453f8a7314ee488c53c514f8f360eac828c71126250a5632a94a4852703648a7428d851a0a541499050a94b578c20247dd8fba0d6c54e54758f4a3bec5378a7307a629c2a0cc67311d94fc605f80cf03854e2e1aa8a9ca61f47dc16d938ca60f109c29350e9a57643a447652d19d723acc2198eb4a533140c1ff4e3b9c7238fc2198e3a9e1b3b1c78b869f1e1949fe76684331d9d499e02982f2924f0c9c8fb89269dc7134c9994edf8ca248c276ecedf1dba3b8a2c2c3e50b09471e59485811641464602582f29dbb10cc76e4f7581a6464251cc743147136b67ba8daca2c307f4179514996a6173463d51359a6e17345bd507f9176233c834959b20fd44262898529077616fa857c2e124424612825d3990c6a37127e3c77f29de1e342329662862f4d5c18b93489f3b35cc1ec8d7e9dc31634b329109215d2d8666485cd16c132ceb33906896bf2d7c6594ec3acbe58da65eccb9197a32fc4ca8cb6977b576c2e185cb1779376635994e89ba737642e485c31bc537463b688eb2c3115fe2bf896a9b9f14349874cdf80fe01ec13f4bdfa8ba3aba5ddc6252772599ca594b278d9254da30dc5db2a4232bc96485db02a6531430d922f0ae92b9665792c90bb6545a55ec139056d09ae1ea826a954b4a2484596cf01a91c8e391802907fa471a53ecdd30b06374253acee11dd21a7c7614a4f8b9231fa4f6d45d25a20a024b3c5c51a61258e79a9134928307d48e34585aa1e0bba294c5132d1226b214cc3cd0051018614c8ac5053201842bc874f15d61db447388f3216221742c28b152c4e1624593852914fa536485f81a10b9e140430c4529853201842c28b150b121d3c575876d11e6217447390b112c6259c0ab836328be42fc26185292b865b6406f828b02fe492a294c29900c2161458a8589164e2bac1ab854d155d132e1ac8f9c8533018414c85850a522b0455d858b099514a614c80610b0a2aec55a852914d20d648b04529853201842c28abb156a1d2431286c527721db48b090bd079a0f64474835703da2ae446786271535132e3488ab6853301842bc87690e821d3c14c85851282293cb12876d11d2239c85884cb0a521b248d689ed0afe172c5dd975d24ce29d24f6c6c919be29ccb7989ed161d14a63a7876d11e6217447390b111d258943a0957914ce5c2c98344cb8e9e1db447496250e82132c55286c9235a55ac9dc85290d66337a552ca6715562a943628f549283161414c8061149e2b944de8061053216145278ae5157a1d3c3b688e9108622ec5ef8dcf06ae1b244a0852920d25824b364dcf95564584ad2965a97bf0a642c28a4f0e9e1db44748843154a530cad28ace95cb1d3c3b688e910861da4ba795a5298655c255ec58500c20a6452787692ace1d3c3b688e91086530caee961c949f1614030964d05322a7c36491a911d2239c42188cf216252fc16d938915d22a1c34395eb15cd27b685f85cf21f5279e36486c71545161603085790ed2506214cc7692cde0a64527874f00c215e426585850eda239c47990b110ba27b44f38359157a1b0c5ef8df8957b0d643a7876d11d21d045ce926719bd279e3a7876d11d222ec53c8a730c4a1a044f38a7093db01843b48abd1e4516160308a4f0532132c3a78ae115ce4ee41ec86b315bd132e3b4975d19c61b141b483591282171c2e58b0e86d32b842c48ae4853301842bc904b0996293c3a780610af20da43b688e911ce23cc45d90b110ba0a644f683cd20d229e485f94d90f32373a14cc74f00c20a642c294af163516162bc938a85331d3c1b4876d11d2132c3a0858506b25c2c14c8b0513cf1e6428145858996293c3a787691f8e29e21b4c4cb0e9e2b9c1b480610b0a2b7414cc6250d8a132c3a787690531132e3b4914903fa279c26583e907fa47a4aff5149949e1d3c030857925324fc4288914928ea0d64a5c89410d8a529493f54b9aa8255baa3aca770b1a29ba8a4c74f0eda23a43a092851bf245241ac91ad2e1655528a4c74f229229e29f8c57916464e2e4c593b8a53315e45728ae70b062b8c3a79149a7720f3499b504b83fa009a7e3c6c50c4a0a6614c90bd059e582a7cec3632db137e636286c71609293e2a68a4e957b1e642808abc949f293c3a7876d11d2233c3b480610af25064b378ce30d8a18949dc90bd079a07b4313860b07b22c3c2e2894106a2571c5674a4f80c21da42bc94192c9a2b843a791a911d2233c527869115cd293e3628625277242f41ec83cd03da189c56f4369949e4ee214cc76d11d21d0431293b911c60f349c5406180c22b140308769065a1d3c3b588f310ba2bac54b8369155e0ad4707835d06be2b64875914929724bf472d82991fba3f1a1b4c06115d62a5c3b4832d06d25a7c56c96550a9a43921b4c2530e9e1dac473883711d2210c0ab967915b20d44168835f19ae481c4c083690602412c103929904652f7e3cc8bde969f47dc5a743e78dc20f9c6624abf944251821b6c22d1fa505961b682f280c31d040308ab51506) (ReplayFast.packedGroup 6 0x3d4299866d81ea0bac195832700361a5c3b0879b07522e642d7866d0fca37048ad8519275e4f949534b9980360cac34b876101ea0bac4939349237a494c97442f99d763acc17c8ab895cb03d4175832b003629dc36a931288f311e45cc803894ef1a5c3b086331e591b8e9b394571f8514ce32a9348823703f408d439f897e12d478141c39ca2395a0dfc633147503d60df80f50f3a4d2a0dfc0f50d664fec07a839f05e24d0c39e87370e760b7c3ce892706560c9c00d86970dc6070c1c981bf036e48bc8fd93650cde19dc212853283874974195879d064e006c8cc92310386155c30e46f988fe4b22371c6d31caa165e36986f312110e7e07a832700360e7c3698ae48a67093c15680d4873f48c407ac79b01e9097601a840481eb448c19582f126860b7c07a85af04ba0e7c9938533269109763cd825d07520cac07a85af05e20d0c299d369221109761958f8b01eb0bc416e82df26860cac193801b26ae363ca7185330df20e7c9f890f5245e03d4abe91210b9e064c7e586e3049209745e48bd517a22f642cb8bce8df3006c193832b05e20b7c9ab8d8f29c650b439b873d22b6513cabe91210b9e2a645418a8b15222a242cbc74f2b0514ce6c783ff0f3603d429945859532163454840cb8db6195a00dc0cb003601b4a2e81b902e9009e1ff92e124a6009c9da85368197032c2cb86f90d1e032c00d85970df21614adb83fe8b0b0caca0082f30b0a419caf246f9803616b46ed814100a2552420183b902821be42a695e48df305046ed805108060efca4781bd0f36494c8cc82f10e6e070c99045978df2032c3cd801b0282165c01390790a6d165e00d814101961e6c8a740cb8036032c2cb8a7706561a247e6938f1f463a842d34a77a1c2006c2d585ad280200a48a081bd23ea3de46ed918327ea109a2cbc0cb0f36006c2cb832b1f9a169c724805c8b2f1e6c00d85ab0b5a0504a0080290a7606f47bc87350e72460c3c492190385032e065879b0b2e006c3c48711074a4da49b295a527a23c1c8938dc114ed032e3cd859724ba4d949e893690196006c29395a5291e11aa2cbcf070f364da400d83270656050429e8f230f124d9492e87011b8256942358527084e134c7ba85969e0f1e6c9b4801b005250f478a8f2302821e249b2925d0e221b74ad2846b1dc7149c34b86770a6744844698efa84331a3c0a040f5a3324fc410c401b81ea249c00d85331e0e3b8a83cc5151f1b014c89184029e0f07e432a820100313b8e89585331e0e1e6c7714f07a692006a76fd1510d0535ee2bc93628a673e3400d80f5064e509c493832b20f216b42998edf05e24d0c39b873b05ba57347838d7b21c25c126bdc7010d2e16b43cd81c32a32466406786071af541e6013801a9f1b00a400d4f0d86b6404a783c0f5065648c42d6476f8b9a1dba77eceed08663bba735d26701020eeca724905a1c24efc7e140f5a81e03d22e0d671120a3ac207ac0f505e5070e380974a81eb03d4a478eb9003617043ce8e6b00a6070c771d1232bc939ae7e6801a8ee71dcc7354eb9a3ee505a736d14727b60e922e0c5c105e51dce83c8e6c8b831e6c9a5879b224603d46e085c100a6100a2e0c5c1003616b49b145c18f36032c07a868f00361dcc7c244a79d7247b20e1c3e929c903d6253854d1dc60b1c36f91130b8206440e180f52a793b8e0fd81f500360b1c4bb86df2226170475e932103221b7c9f890f503863f2c07a827d12120d049fe4eb9a122471a759cefb1c8212247874b279d7210e475947a58f36012c036943d268602fc05e82cb01da3e3200dd40f003518564ea82948737396474b81611c81047677e811d1e0d0bb61528248852b1aec35e80810575006e00d829528ba47849fd919100da0cac1789343017a0b2c07685ab1e464b4c12787a4852b006c9a18ee32256006c9fd943d0f36093c14a8f151e462c9c1cd82ed22424d2c791846b1502097407380a5013e1acc92e802300a243d498342ed843a086433b8685019e4fc423586150d663c3214ac01b1dc616ac2d3832b036e181c14a82ec9dc7006c9a18ee2a33346bc9cf83a89dc71e6c9a58ee2a2433aeca458ea89dc74974593832b2256006c9fd943d0f361a5c2358ee307524e7c890914fa2460ffa890c79b07520cac2d58f23003650f429390e10cde19cc48486dd1eea109c99e803500465c0c05394749dc72c9c1cec71107391e963d2825d14cd2c9e00d82f294ef3dd421344a7a3de17041a082ec8037012c00d84a722561be453b832705d62c9c98986db0dba54ac1ff8ee30a4e3c8c57e8af715e22bbcb51896a9dc7109c77190f49e1b0ffc2934b278f36496a53bc4a70df23c8c77246158e1e185237cc79b0656032a30ac6152331129e00d85ab0b4e0cac0db860705de0a5639e92d30b75006e8a7832b0b56249c3cd9051075219b487e84a7052a014c02782010d2e497430f801a852b453c19589270b5641443cd83a90cda129c87e948f052a497453b861f0df129de34b87672a86193498746f98f360ea400d9123014d006e79185ab01f20dc437c89090dba538c593852721c2006c7868b08894f453c19585ab1e46523c53b801f0046014c027820108d6497429390e1084e129c068815528e929de8a7832b0b563c8c828879b075219b414a8a770d66029ca3a819702aa4d2c3f24a77a29e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x279230ac7e50c29108e3b09503083e108a77ed4272bf92f1e5e385c71c313b4e93f8ed29deb13b42544b5d96ba171c65246bf85e21b5c39e87370e7611dc35f4ee38042027a76ac74323b9354668d8d5103522dea766c7390c723b1e201853a800b3d1c7c98004996332c49858caa9d674d249ab84550b593a8634e86ba86570aec19580389d1700e423e8c0892bf0a5403f82bb12be00e26f4d4931bd24e242e68bc29cdf3f7c6974e578e4a0eaa72acb4b0b96313222dc45b08aa4442679c74b0e9e33ca728c2d106be3e823f4c179020204f43f48fbc9c83170c6a84d418b923502703caa90b8e299a6f9c6cb0f0937569798fd31a361b2c6894ccfae62333a6e5c6cb0d9a31fa6dbc4771be6220a6d6c6cb0d9a2a8a635d4531fa91b0636586cd18b914ce29986c118d5369e3a196dc8acb4d9c9868fe10aca4e3a697c2bb1a551b0629986c09a2f29fc2e38b2899770f349944caf8b9e1b9ca514bcf8296372c2b5419b9fba0adc0cd834a973717249ad4b99a5f64e925c9c737083e53e237fd2050bc21bfc1f88db88cf319e496e4b81a6ce48fc35c496592ca28ea26ac4d514fd13ce279952c87531b3c5d143a7a6ce0ea401b83a6829f053c0894b27972e34bc5cd4b2595e239bc57b4ae5a796070430f4a779dd629dc77843fd87fa516a53bc4351dd911ee2d5847a94eb0ce46894a3b94760dac1b18d12947732dc1b08cc8943352f450c9087086e421250cc435087242324d6cb2b0dd22cb2493caed06a22b6a48dc14b0a3e11f42df48f59c5e1ba46e9480b8c720cae405832a874f18e41d34811acee59ca3d2c7550f1e3e9448646ff90220dac65d8d168df3188c32246c186b22d72336c3632ae9186e30d86cb0d9a31ea333d6f504f5186e64686cf1ba9178e90285cb0bc3592c1b0836319710bb636b92a305da1ae22cbd6612c41164e36697588a670d6c1ab8b9289e70d8c5b444d5965206a4576447b9e4641c2191c32315b90eae3a194b0875310a4a2b936701a6369a1d3c6d322be1ae21d2cb2515d10e6e26a84cd0d810cae23a92a2858b356c1a98ca884b7096c2dd427988f617920dcc35b06a629aa07ac571089a15da00dc7a50035029613c82810db25de202ed2bb0ae5006ea4782c5003606e405289e301ea01720dcd12b0371086617981fb29c906e6162821920a202943cd83a500363ae416283ab2cf206e47ba8221221a0e6c89895b70d120ffc28489090da60bcc9638dc1009e10a476e832a87370294a308d8f0b5e3b92195c47f14ea36b2162d48f058a1e74052839b074a0cac00d439b858a1e74052801b1d720e6c0db8ef52696476c7ad82ef0e7a1cdc8fd84250d2d0e76367953687370b1400d80a50f3a0e9c195d511195d0be6a3488f517010b2e32a8696858b029489382cb014a006c3ae868f0d120be416382ef1d721cf416d832b058a3704179432b9eea43d448d42c5858a0b1c3cd8ef5085213ca165d48f06560b2c3cd80a5073a0344a0980a506560e74068839a873b0e7419582c71d720b2c162879b014a006c06a92b305de0ea41d385af21ae55f21d4c19f0b5e55f21cec32b0f3602941d480d121ea0e72279d2b32a02435c2bb43a98656029416282cb1d7203543cd83a9074e063486b89ac87530cac16282cb1d7203540cb819f13590e761d3839bacf24dfa1c9cb271d750caea4782f98f3602941d283ab03224fc41c180a52cf106d676a8ed308723b32052d549014903d638980f51d4102961ce80a5036a0cac0a041b5814a06d41ff801b004e164c2bc832b064e1e6c703936526d25794ac782f11fba1cdc1c9846b05f20ffa1c9c557298a4c3217cc3cd1b6e173c17c839329d22c2c5948ab115b62cbc2e28353205d0e4e3b888e911760e6c834941d07250e6e56a90b315810e4e65188b319090be65488a8b152622cc54c41b5814a06d4195801b1e1616bc3ce925d037a176c30e41b580360294896832b24ba44746c78927064e1a5c2cb879b072655741d481b505f219dc212866f01aa050c9b682ad08d65a1477143938656497434b859700360294896911d1b1e0c9c1c9839b0cde4db4ad2846b1dc60bac3f2918327e50e6e195879b0d2e165c052832705f3149c50c846a81eb178c2f08ef4814b0e7405240a78cd25d52052d54901ea0e6c195869701ea029405382f905d6249c00d8533003603d417580a5014e0be4195869709e61d8419387e5245e14648fd45079dfa3baa279c7610cd25d5439f856126650be617582f90c221e741958327003629dc30d40a781ea029c1cdc0a505f3194c91841d38c6611e2053c0f5003602943ce83a905d6249c1958a770d2e029c00d80a50f3a49740e985e10c39074e07a80a50656370400d82eb14ee1be2053c1f503f60be428384f320ca0dc4a7840a595ca03d417589270656006c05393f121ea45cc0e985af1b1e029410081f90c9a194c23c839a814b03d40e982eb124e0cac193801b0d2e0294299c1f503f60be69b6866708f102961ff8e8b07261f94052922f05f1074e175801b03a619343298a3b07371bfc48441d380361444175832b0d2e1d84af394eb0a75029e57280f505d6249c1958327003619b410081f903fa193432a80a70a6616bc6c784791cce1e6c1d490fd1df6396476a8ebb1c820e6c763804503a609647b88b59166a2d74b5e8b488a67) (ReplayFast.packedGroup 6 0x27c42d14db380fa4dca69cc589244533ce0609314900705e4401495f8a924d221f9c95f07e600a2318d12b0c612fce3458bc081770b6c0e380bb2bd92f6e72b91ac97af1b2c9a78bd68c6350f43184bd78b8a16345df84dd07aa586c2e8848f27b210ea305c7690c1518c600d868b0c612f4e1ec86488c6318c400d8eb92a152ea6a0794e88c9f16345df463197521d245ed8a9117e60be43188d67235223a45e98c030c9d2f4e5e8896b17a518c617c8d670c622f5c1a9864fa686193a5edd1a911d222ec5d482f90ed233cc6718bdb0cf533ce5d491a911d233cc69c9343117636cc6478d451c5e300a6d9ce7518765af46264d39a35223a480e9343117636cc7178c83180634e26d9ce751e2a312a679cba905f2302c7c78cf3235223bc46493431b661e6c6e28353197e3cdc9b482c49b8b30fcb5e8c529753006c5d481bd0a0229842e7946706ba469c388923097533ae43b4934304091c8e3c08ba90e451f761f187dc9a6f07bc4694593aeb6164c7a146678cce327a67ec5012c0d33ae2c59104998f3f7c2898dc49973409c8ae4cb5825a3c72045c0dd0115321e06991428447088c75342e385c641f2609c7410e92241a2a4c54900a21e825bacce91ae6335c69a4b718b9a12422f1c4550b49176e2e694ec85f31da417882d905f21a4400d8f928b3302fc128447b84822dc220fcc392342312a17cc2f90ed23c921fed3eb26d50be617c943d0ed2593a17cc2f90ed24f44ae342f9a7a21da417c820500c204341f683cd0c5a22bc8d488e711e642c442e841f07fa11ec2cc858b198e32d463b8c368b3346a4479885d08f6239c85888e9112e0184316859888f7332c61d8c7719710ff63b482f9040a22bc48180610c5a04341e683ed2352239c858841f08f6176c2c58dcd07f9176e48180610c5a11ec8d488e7216223a444b85998b320ff61fe91f08b3301842f1852d0a1649ba23dd1a911e62174474884300c217848f886e7274208b47e98d152862313220fc74900c247641fec6e7101d0be69388eb900c1081617c83fd0409105e36586cd18710f8e36586cd17a108161f18749082e006c8d488e7106e1c8c2cc8fa50bb611ec1b58eab05a21d8420f94671f9a0bfc37385cf023e08142bb87390d05176e8d488e91176176c5ba8a9d06b650741ec8b728bb71e048d488e91176006c2ca8efd2a72262ca5445998e4646a4474884311761d245d491ad0b32176c6928f4116d1176e8d488e910860dac8d0926528cd16664588c870a32176c2cc8f411cea53d47944ba9a9d21b2c3668c4b18723f4cb5e822d0c5e320a391d1a911ce1d24aca8c13235a53a44b28207187e1b3c675420786d6081a20bd3a70c62006c3bf8b3f2ac23a141e68efd081a2d121f1c7231752240c8d483e311d2239c4799467108621742e78c1319fa3494a6d8e0f082e395267ec3e32352239c1bd8903065a40a40f78c8706722a6a643cc4b0b9a2d2a609d1351b7a0ce4aa94ba99752240c8094ba9abea240c6d691a911e6217403089651752081e8d488e7106e23a442191f128ce130c3a486992d7a0b447e982ff045a081c31794450d9e379a5d4d2f31c1e30fa4b2cd370d9e314a391c723167e3d049e34723920618c63a491a9235a23a43ee90230d962f4223dcfa52d7a54e21fed3d105f20ff403083e323e2519c37385cf1d62043434886312206033c28c81550b750ff603083fd05e10f8e4819699240a28ec367896485f30f8c23d872305e22b6c39e82f9236e321c5d48785109233f4563836b2342463c09c93228e4711ec1f182f105ba1cf4391801b2be6321c17c8c130e862cba609d52f11c22b6c19c8ac68e4711ec1f18db906f60cb48148a99165e07bc558447b87c61c8c9e8837b065a36e4348847a8fbb2f5c3678c1287c70f8cb2787dd1f963e3c84390791e522cfc692889d2d7a07bc72a50798e9246b45ba90791f49421eaca8dbd18ea54da78ad6bd18711f763ee8fcb2c9d1f7617883e32c9e006c39e82dd2be61d243cd9309210e1e0caca93a72a72227478a81ef0fb9421e3a491ad16d222c4842c3392b090f8e17893d105be0b741bd8061065a04341fe83e30b563c8caa35079a74e54e4206889d2d7a0f64b4848b1adf222c27e5c68b00350f1e17883c71f093bd65ea85c317a52ffe5e686c917fd18f61de863c8ccf1624646461f8db20aec03f866689db13b477a8fcb0c3d36468cb8d909e0f140434b4d91a41e09f2200c4011b213b3e9b394570d793ad67838a9884473ad41118ecea0cb0d64955505186ae098cae98e0e8c7b438c31e502f909e55fa188c14906210f86a008f7907e60f847f0c94100713f562e285c318f536ce65383531ab12fce2c48a8c954b1b7c5524bdb9cea5d3a510cdb30035198e7ea8bfc8c9f2f6c5f9874f0cc50f1e1e38a210a2e3e54175864e9fab2fdc5fd899517f1198e5f78bf10cc62fb2679ccf32a6d37bea688dee99e733cc8d64fcd8e9e0b449f04fa5a8820d4cb164f479e8e2b4a7d0c73b253d0eae0f783aa9f270cb48b04f75843a399cb614f03a9523c0c45c4f71845a260218dc3d906353d6e14d94e49e8f160c5684f2d8ed6239c41b82ff041a366c9c18bc087fb49c41fe810c9e2b2c8c0f78aa90b062a9a783ca910b062a3a3eec7dd14cd307e60f8c2b184615ec60e4631a77618c41244f03906e)) (q (ReplayFast.packedGroup 6 0x83437796d92c7a0ae490d82fd0346040ca8d44f3a2560f8a20bc3cd0df10f8e31f815d03da069c16683e3082e587c6d68bdb16d213cca9691a90bee23cc4978c7e882f18fc7e581a7059a105c5d4815d03da404c44e8f7c882f05740f68781113a105a1f1cb3d278e2f441f18f0c834f069c0ae81ed0d9646a447488bb2d0619220d3c2cd0e9a0184365815d03da538c5ed81a70e921b2c17d876d11d2239c45d90b10c920f643b38e42834f1b2c0ae81ed059a1d34a718bdb113a54d434581a68ecf1b6416d9301047e2d8a3a6d12b281e057400d86cb059a1da40f6874923520bec47486210c4a22eca4b864920260f341ec8e370e9a0b6c289873f1d0a1a2c3b3472383f60d7478a8a3a859b0b34391441799060d6c5d242cd8a9a05744e7801b059a07b440d841717b61f7447bc59f26ad105e0ae81ed0e92105c85e835b0c4a32123eecd252aca2cfcaf58f1c859b0b34391c81b00c1069e365815d03da22740308699235223a445d864907b20f541358b27141e598450893c1034e336a166c2cd0e9e006c365815d03da227417d876d0c4a23a445d8649079a0f6440d872317b61f740fa897703f656c43458e028fbb006c73f874da73a2ec2391ce7f2ac9199e16d90fe8c3f4ddc2bfd28f11710b3600d815d0d1607b43a4881b0d960bec44e86251a15057617c815d160a081617c815d040a15fc166833faa52404a166c63105f20574102833f1036018416685cd235223a447388f3119e42c442e854d1b7a144cab08fdf05b22d5c7078c7706ba44d472d82a902a6212c6f4433f8c620be40ae82051bea404a166c2052025081eab18300840b058c10386310ed20b3430f95c7040a18c417c815d1fae554419f86c30f021db496d88e911e6552c6a8461f8ed218c4ae3854d04090cfe67c940319fd0b3631882f902ba4bcc5c680610f024d0c3918d1a840f081c318816300c1081e0ae863105f2081c16682d90cce50ec19f861f07510cfe7a09528859b057431882f90ed2571c10286d9067e4c84a9442058c621da41bd82f902ba3f5c10289bb059a5c52333c2f902ba36f419f43a9a8aa404a19fc63105f205749a195772025081e3a6815d0c620be419f8511040e0b645fa8f41295a0ea430fc29b284e187a1d4c78105f20ea2103c74d0c62057419f87dd05f21b0c3b495c726423f5c3c088f725b606a46a8820718490cfe0b1833e87534b7c9a18964867f0be4318815d0e9a1e0440d86cf07524d0c19f8fd725b606a46a88c25040e33fa19fcfd717722dac5d68b4316f616243a782d113020dcc796822d067d0ea63c0815d05f2199c1d48f8f293630fa47bc15d05f22b023eec15d05f22dac90b88f310ba23a442186c316d60ea44af94d716f51d3631882f902ba2b9a391cbfd040e50fa2bfc631268658ba20fc74d0afd105e3a48ba7167a57845a8415d82c605721f9c1ef04cd0cfe37396d2867317345ed415d8c62057419c93432c290ce60ae86310ed20ce4ae3835906a2018448192050db246a48f888e911de23c437388bb110a21d445a833f1c860fcc9908b7887e7509c4818fbb0db22f5c1f98c78867f1e041ec8f99081a31e43458b7c867318c43b495c70c6201840ae89030672105c3a7876d11d2210c3918e43083e0d5416892b11d565af45c794670dce173cb69822d28420cfa20fc63102ba018420b83390e46390c48186d911ee1d3c3b688f1116a23bc43a88e9110a22ec9908c1317ae31e420f874f0eda23a445d888511e222d4477887517ae31e4a1389030db223247ec86e71f760fca391c74f0f020f647cc857f12d6103463c8b770af20bc439e841f06aa4ac47e68b8f023e3d3a20fc68b1a39105e9a18b5e86732cec1aa934317d105763ee86310ed20ce44ba841715721d3c3b688e911e6210c42e95c70c6217dc1b18973071a383c0ae8b750a9a107a20bc97506721f7431887692352404c479885d082e571c8d488f310ba23a442186c305f21c8ca6b8acc882f2d9420b9343196e4a6c2a68ce892eb0ce43188769199246a44ba88e729b6571c53a49758c620ce466487dd00c20be48d4901311d21b0442193431a26375475596bd045a1b9cb698d76867315bc2e685c506721f744ba874f0eda23a4479884310ba25ce318806106c6383c4b986d926861e24a6b879916f125ce318876912e6571c10249758c621da45b489752b8e153410243398c621da45b0874f0ade1734a6d876d2b8e239c19c8b6e96c31b2c3188b6120252fb611690a88fbb34643ee8be10e9e18c45fb876d11e621744748843167a1da480994d902ba571c8d08bec8fbb34645f0874f0c622fdc3b682f90d861f74479885d11d2210c9a194d717d9346631887690ade2cfc2e68b372b8e1d3c8428b38982735fc68c895f18c5069e3a093d506c6431c0d181a71826463414584c31e7937463a08dd10e4a4fda7d2c2e11a553e4e2c690a29f1f377c3678c9e9efb37842e38ba49e870f546da4ceb87ae33aa592d60316490ea61d48b569e3b45242e485cb16a13c560fe94c0928300844a04efd85b259f272ac01f1ca936ce01a8f7c99fb0b6c6d945158f3233f2171c63705c5045628a811493bf01f403f834f13bd19c63b186708a631724298408f8172023a6d0c3511b413ae607090ce9caf0ec4ace4e5581864ea2624cfdf1891145e28b93a28b47) (q (ReplayFast.packedGroup 6 0x169c03680f101da10448cb968b00d6007c05e8155017e0de41968779000a481450c45a79486006c9a185a69487006c19687790266357c00d93430d660ffc52145a78b4e3c841bd82151de1290e53b938f085a3e8c954431b903e1c3c990413380360cb43c9936502650b7e57b8af115f22de45774133a6860b7c6af801b065a0c6c1ff825d02661de400d837b1b9a58443598f21211e3f3c579854b1b550c6e00d832d0ef24d5a16fc01b065a1de400d832d0f260c6c1e5802905e20c1454482df1e422e5216fc2f105be04cc3c9801b26860dec49c8dcd07964d64387871119f259ec30b91210342173cb188a43226e30da5cace492241290eb1882b52b163f248318cdc8637006c1968d5f26c62e54adb8a4306352e563598b9500360c6e7308f2f15ee2bc457c831b15dd342e0ba8d0b02e537563ca850284bb007c12e4db786920a749d24dad94ca172c5464dab95122a8455b958b15b9366605e92d29aff02fc9494a7786f629da40fc5270eea207a53bc21514ed357e00d868f0659357600f82e524ed354e81d84bf2085354698b91c904f922562e588949a4b0ad46614d1d83525a3a171c23b05c500160028f4908663d647ed8f591e963e5a68cd1851a4132d63b29185196a00e2685c18d26052e863b28ba094eb0b9453a4cf9a71e59ac2158cdb878616e2669ce990d4514c6367853092231d449ba454f8a9e24446664c858c5a203a609cc13190a52d46184c8598020d645a34c798f361a2c7364a4b8e86292a4bac14b069e25d48c94c139856171c5a34be59c0a170c70c4bdd9856170c60e40f9812a03e25e8cbf90b862fea5b0cb611916172c5aa4bad8dae36da2fdc6012cb217ea5d4ca8b07b22a325d0c2e51eb92e6e6af8790970b563429d4b7d87de026482d4b798e86172418d4b77a93a354a5bac12d25d921de1ea8877269d2dce8f583f90a792dbe6c385c31b312db62868b9a8afb14342be951c92331bf48f144aba1c224642554a4f9faa293c6454b698c7e36ac1ec8f4296cf4c7440782a12c1e34b40cc8ec096c7144c12d41b983724e2c5334a7da22e29f25b0c5c31cf92d7e3108bf4966f0b848254b278da63a823a6c3df0e990326b7180c8957b08f42d14a758a3a4b3250ac07f00f609f24f1c51b007126ee1eb83d51add106636f8ecd26d21c0c7dd86b90832006230ac5c91afd184e39e8d2088eb185430580610ed211d428187130e125c4c30989ba88eb040c30a860b00c21da41188475010226ea30ac6150c1601844e7c71526d1185630587690206018436b863f065a1e2417989790e0618524ddc32d043125e604c93b292a31b5c25486b92546024c760480d8e720aec0a4960e87570f8c39c83aa8e9b1b5c7bf908908ea0862305c1030c1606f44f18e8718b21bfeaa486312306376c33dc54d0145182e37f857926ae1bfc00d95490c6207b430586cb113a1a2c33d46ff8f36006c08186ff2bbe1d243b588e911764c2428995d08dff1e6c9b481032a9218c40f6879b00364d948d488e911761d24aec8dd30c7e53a4ad2937720261a2c37f45a3ac66168a391d40128e5069e28c81a68dff35741a98cac89d73af41be43e388ee585a1d5c477101e5afc0a5911b10190cde36683aa859b4514657913c82071da41668061020611dca03919b12a213dc40d83e322220f341f7833709e6478c37e86ff0e450cde08182cd00c21b5c9b0911107de47a423b84a901060f341f187490eda239c85884df017a1d342fb8103059a01841f187490eda23c445a88e9112e4a3419b840d2a6a374219bc2cd020601843b483e3251a11dc31f86cd18be318cba8852d09d6142c19b81a68e9b1d243b688e90fe222ec1668061020611dc31f8ec312f22d9c3a68dd1169230f42758abd240525461668061020611dc31f876912a11d363a4876d11e6217447488bb0d9a1d3473a91c516da06a4680474d97ca1d3459b497999a630d473a8bdc87c720fc2cf83e28e471c8ca3387392ddd1bf623b940d0dae1464a249193263a066437e84a9012a482c34e92d48dfb1b5c38492d51f2117dea2f8caf217d0b0611f93a4848b0b0412244ebabea56a450a41b18c661b5c45885f708ee488496081b1054208f401c8e550dfa13ac923497588ca54224b9c1392c1d259604d828092bf1b9c83f48b1a81a13ca3eed4e71d551d362e390128e470a840d3823d26f517de04d83ef20b513ce23b8307122a1ce449443e388ee1b5c289928507d64c34b078199202d0cde39c86390c764f1449483ef24690b36aa48102844f144c0d3c80f263a1b9cb28410387c613cc03086d90c7e0b340ae81ed034e1d2439191a911d2239c42190b1020642f43968dfb0ece08b4b0a833711622f6a081d1a911e62174474884302ba18fc0d384f300c20f8c39191f10dce519c2618699059a1e0408186591ad65b4c1168dd525b60e2c0bf80df05161bc446c82270df217cc5b2898116e5089e5158a270f95040e3c091a911de205c0ae863f034e13cc03083e30e4607b42fb81030df22fdc6648d77041a089a37cc1a925b5040ea3385d5280646a4473883711de205c8f884c302ba07b45b28979167a2e945c290a5041a1bbcb1e82b905fa040c8ba45f7a352239c41b88ef1192205c0ae863f034e13cc03083e30e4647c4a3384c303da0b345158c11174233a46f08d73214a) (ReplayFast.packedGroup 6 0x7d410b865b0b520a043e391208fd346a450e47298c2a0d8436c8a1d04aa1e0c8d4946723e223cc2e786e710ba3eec1c585a3055e025c0fd828086bf13fc30a8baf143a011c12a81570f06018467786990e9e1db447488e7108620dc375896706be3f348558cd7240e1fa4b6c46eb829608fc70244ff84aa011c375809d213213fc0fa805e8dd707ec02f44ff84aa5a5c02341439ea202747b7867f02864e4c0fa8dfb128d050e27784ff06ea050a292d1a925be0d8447488f30342210c42e942f07160abc09c931f07e90fee70085c31c290f466a485c31aad0cd69bd8d610071011e5d78c9304aa293c1d583fb2d261e0c1b08749194a173c8f886e7098646a496d94a311d2239c47985ef02fe1ca445d885d1dea26dc4d98c8b0dd61ba41c5897f05720cd4ae48525277252cc16b82d5008e0f42652cbaf1926095452783ab07f61284b494c939926170c6524c5182921484b0743ab875656925f5c25506ba0d7c83789668c2b5a1c30a8d7292cf259c6a08d3492cf170c4b34bbdadd22c3a55ec6d90502483404b8abc8a1f1ebc28783f4975f1e4c8338b61a246293a4bfcca10b86323a394cca30b8632421fdcc4d0b86314212ac3fb12fe2fac081872904a925fe4bf94e30dc24c4a4bfc3fb29c61ca412a893500c11ca6adb94e287f7538cadb82550dba46a43a488e721621ca42e787911caa538cadb82550e9246a447390b10e52173c3c8835d11d220941fd8b610dba1dfc3c182e1069208b44bf8beb26265054add928c92ff1ca417094e32b6e09543a491a911ce42c42e7879106ba0d2c2d98935272e2ef43c68bae8e53538cadb82550e921ca45de8e490dd22ebc1fd8b6129c656dc12a94152bc225fa724c72929c656dc12a86dd23e2392472ad31325293926a7195b704aa47c41ae8bbd2352239c85888e9119e1dfc1708349271208b45d7907712ff1a145f54729a9c656dc12a86dd08ee4c74a5187390a3e1b9c3c4940f24da1ca48f88709252a12a4252824700a248d21fdd4e32b6e09544bf91a907f6239c279940921625c2494a928d1cbe32bc8f843fb87f62fac5de862529c656dc12a86dd0efe1d2499d93b903da0f34724809b05021c4caea4e49a9c625fc85782f08d471d8c9c643fba9c656dc12a897f2352239c85883fb177a1a8c3428bae87f7095c31682a1047a49bc1fd937a8d47538cadb8255235223a4467934b0f361dfc31486e923e21a8c1ae9385252938de8d98c769c5708c47cd85b89c331a3ca114693a8461a4c00d4e05a8de3c026fdc23b048e5692048c78701225b6cabd4df5846e09f26f4c34f1bb7054c7454dcd8db24c8218bc01b2bae0c5a6dbc36105bd0b0616093010556051a6d5c0050c5d2dd62888b752e9935fe715801a9abf2b6cafd8aec9a0b0b6c9d2439185b636da0f1c2a706120e448d781e3274a0dea089c7390e76044a67cca47163133d619396788a93168428b410d8c5a3b5c11f810d0542152217fc75505fe59148974a5194a2333266ec1fd05f1301e1bd903697db0ca40994b95a366570a0a7c691094d04ae095814e966f006c1964af38e7e438c08792c2939f327c0d48c6492f30d5ca914145828a213c484c7630de70514427863f0ed2523cb278f850ed20514427948f2c9e07b416c940103ea3de414d8ebd079a14dc2bc873f0c421bca476cf51166d0936ad2824c909f182c03046f3a1761dc220cc07b010212a20a2c1450a2618cc3b18c06841318cc379880e828b182c31f876908ea18cc3459711065a2afc17981fb083100160ed800513aa013c4768209267e213c8c1940f049205149d548ed95e600163488209000a23b4379908091db00140a0897911da082436981db13aa013c99f8249277a02fc0678d7f121207240ba497984121b4c5ca89d5139e25e25cac005028123b6002814115e51586214867311fa15844764af38f324da44ea804f267e5a1253bcdcb1f1d1bd642789d484135694b4240058d1e2754027925d14ee006c011879303b601fc01d800504925a1437b8208800b565c3c995a52cf21b4c34480050e3a1de437a94570d3a537c0a14a77817e4cfc9dd4823845e340c4119076948733d42e18d0487c70f8c1d54a19a64a1cec18349518e5a2fb46fd43e38dae11dc1f196bf22361ce4866895089171d14a8242698e861b3c45d8825116e5074245826892bf0d4446b493989f61e6436e895f0e39207e558822f15b51c3e54685891521169e97091bd24a6019213bc04f04ee080a1bcc7d710d2152c25f9739210509fe11c827e86373bb421b8eee85bf0ad4828413380360cb4344800580360cb46af8793000a56dc09993652bca4d22099c2df000a006c196813305d6006cad595b70a9a052c81742df80360cb43bc800500360cb4adb8d5f07fe0bac025879305be0de43c442df8036357c1bd8dcd000a0cb4adb804b05be3c8477842df8036153449c82de8267006c196877926ae00141758d5f00360cb409980530eea49da099c00505d6012c7338d5f00360cb409981c51e420c6c40f8fa30e0a3aec74b94ad1df63c1478b83d70cba2c4a18dcaf514de2bc455b8add15e60d8ca644133800a0bac025801b065a0c6c00d8d5f0d6629bc56e835905bd001600d832d0ef24d5c6af800500360cb4adb83ff079604cc3bc925d19f2149a1bcc70f103d0016099801b2686)))) (q (q (ReplayFast.packedGroup 6 0x410c2fa81f08017410c005903b09ce3d8c0f8807300b603c481f80a71d7203a4078903f096a3abc077903305120a1481b90310682223443d87b7011a40f41d9848508cd0236078903f01ae02fc35a82b11c8e407c0ed92fb0662094c1a280f301190ac6240848914520eec81c40e9a08a1434039805b01e240fc053828b1d7207c2005c4ff208603c481f84b500161efc44983408017410c00580e9207a0f0475780ef01da40cc801828b050a411481882b1145103ce0ad8fe481d303c481f84b501d2223443d80f30a1b40cc0778eae81e703c481f828b208a201c07940e9814e03c481f80d709c212147b180e92ee240ca005c00b09ff3d8c273c0e51d5d0d0605380f1207e035c273400b81e240fc82184b5014e035c060807300163efc02b818910f21f2c44588ad09c2122481c85d90a7e150c97390408017002c0f8d00301ef03b475740f381ee40e2005c07301e240fc82184b5014e02fc079853f0682217c0f8800100163abc0779033070640f4242808b08d2094c12f82590d32407c97d903087073abc22890e08683029c078903f01ae222c2708489090a40e481e90e1088a3aba079d04302fe01cc078903f096a035c45481a1014e03c475784511426285c2af8618814f03c481f80c10862029c8208439086e3abc81c903b01de039407683b901ee40cc7b19003084e41142fc853f05160e0c821834102fe23f4079856300ae3efa1c1c0f1207e029c8208eaf01de40cc21b903b087240e407b9045051612dc21880ed200617e40728f6300e6035c9628fbf00ae05ec914924b090a0d7e1e8903c868303c481f80a7208210e481c8eaf009a10dc81d83b90172461488f80ed200617e4077861907060e8c667903681e703c481f84b500e6035c45440a789fe10c4078903f0182029c07b81350cde40e42af85571d5e4d9c7df904301de0394076903d1c42236c02b90331ec6400c1af87b510be07c486582850d32485481840a789fe10c4078903f01ae0304822850d2086156c81c92ad07724b9c9578659014e19cc29f855f0aaa3efc02b81890c2a0d0481980e901e63d8c80185f50efb3eac398c16122ce40aa1c1c0bd017e02e488f918507050d068219045017a02fc05c83411ec6014488f9185070614163c59036868303c481f904505160abc821818900ae12dc06b8073289a1e2c45590370de21a641a0903120be14149b88af31d451856078903f096e035c07780e501da40cc7b19003051601cc8c082f68ab7143482180f1207e12dc06b8eaf01de039407690331ec6400c244835f0bea5812286c0f1207e12dc27f843101ae030405e8eb72d96155c81c903d084e01e4241803500463abc03380ef01ca519480190331ec63efc1af828b00ae05ec8c044ff886203c481f8eaf207610ccb45903888b73f942ad8fbe85ef01341af8485207a0eec17b8faa86bf391c87b901e85ef0d7c17b8655203d0fee07b903a87a3056c1d0c5b51fc903c60788eae86bf100c158c48104ab23947d54107961e06a45394093838e2d3a023c2550e623c9430a804704a60eac083809305621434023835f17ca0e848d485c311e60f446c240938e62041c12a8f25281a1854023825307561b74405847718a2466c34b84f708b62df488784a918120aec19a84ff08b2024c768880f04861c1c6c6865b22410e86286804706be2f9471b8d968563143402382b107421d248d495e111e653343e383d190ba31da1d0c50d07a20d845b742b1808e0e841e8822f05610e8628680470e9246a4af088f3125e5332158c50d008e1dfc5b783fb03de0b7a083c2550c2a011c12983ab0a1a055c3c18bdd07422f441b091a925be519c8f888e911e6173c2f784c302fe1b9c421885d132e264ca5191c318520ac41178d0d22da42a4083813c8e6356dc30a468daa2a39d230ac50d0c2a359c3988a1d008e0ad412a877d19de46a4479885d2d8a470c1ae868c8efb1cc450e850d0c2a359c02382b50f062e52398c0471ace1cc40f7955b18151cc6023850d0c2a359c15a825304aa1cc4ad28dd312ce340c414885923851cc6023850d0c2a359c15a82550efe1e0cacb8cef17d60b7c116935112ce4a843178e2e8e530b840a58a5d069e0d7411682de8d1b29744b3450daa9214343b480470f364f4460587e911d222ec9b48d672d9a374a286c50d2a922872286c7292b6e4f4400d868d1c5e35fc0238d670efa302cacb86231cea33bc45c82d10eb21cc4b748bbd0b9214346ee47298e5256dcadf89668e53011c1298255143a0eac1e843a197e2170c5f7435f84aa011c12995a51a8e170c6aa4047808e523c1af804728120e82349c09d20b6314423b86e5101e3eec35e87390e761ccc11c960f1c564ba405243a1975e011c349860b17ca23d41e8877f04aa0d7c3948847175e011c3058a430f060e82423c625108a211c45e88cd196652ca349c04704aa0d7c3948693175e1e0c1fd95cb0e92338c3b588e910860e843e388f586be09549a087288f8f39046a143a18dca3f4c8d0822d02720fd41d0942e8e53011c3cd8b6089ff0cac0ed880486bf011c5279067143a523c3058cdd1815011e12a8baf008e13fc50e835f0e52071e52e835d28ce173c0e34729975e011c27f835f0fd223cc42e8615143a09544b3872920d650341b091f1238623d415786df05b20a6c6b38c0527e6) (q (ReplayFast.packedGroup 6 0x22482080d7207210e429591d7014e1ee400a849881af00040724089a07e3eac01e8eaf0546022481d80d722aa40e206bc4b301ad022606e8fab007a113c2ab855f20863efc14980fd0fb21edc3e791d70112046481c84810a46013492a42a39d5e40fc06e8fab007a0a8c81d844f21c240f424284b101121ed43df885f1126139415888a51d6e400c2fa90428563113c870903d207e201c81c42a3a07e3eac01e84b3066240e406bc4890866035a149cfab0a7e157cb768fbe850b000424d8081077608649f4406f88620004037425f80e63eac00080fd031245d4ad082830fb24dbc3db88e5200509567d580fd02c200f4927902a815740ec262800104aa3abc22e8ed90a12410c0558f63009219ea12ac1a120763abc7f284c50002117476c8509208609547b1804902de028212ccfab02b203fc82092491d5e065481c40ed9f5603fc0bc80ec84430a7c1559033015a40da0cac3bb009a114c76240ed8fce04f2056c0df23f902ae26285eb01023eac000803d032a400c308818d26de0a0c05680ab0316062481b8fbf054608848568109206240cc12c80ed010e055c0aa8375245d03b681890410f721ed4436881923ce40e41dd9245092a4d5c34c8eb1272a101c80f40ada08201cc262808104be036c81980ad215a03b212fc541097e016c454419580e612fc02d8fab000205fc06c8161249606bc14187fd22f61f6c0ca8fbf0a96568212acfab0bd603fc0c2815f04aa410430890032252458c3fd42559f5603fc25f854120c1084e8f39599249105c629f854b2c563efa091c001024605c40008eaf03e3113c03641dd889a43820d6d45d1ec505c67579039207e410421c8fab0a561144578406f80de3aba0adc01b098e05c49318fa3078a0f0c33989a90e7e0b6c0ad417181d20b6c16c815b842a301a09bd0c91d5d048ea3b8eae811b120424d808d09c103ce0bd8a550a8a03cc3fc410ba19240e2080d045051640ca07dc5b5208503de221903a81e721a43eb8415002a048a064c32314dd01068fc804109120322078c70d206503be22f800a81db141482240e5a1a23aba06bc0dd2e7e0222053c4891c45001e000929d22aa40e47f28fab02b24734821800b08621174227903f1aa603842fa80070117465c7b1400b80da0006000800b1fca139c0808f628017002c00081571b31000600081f0800f1224ae791d680030004821817f01e240fc2fa80d7035e000482180f1207e029cbb4880080033abc04580f72006002c05e80e51ec6001c000903901e240fc0728f630116002c07680f72006084c8eb87b50f8203bc09b83431f7e4a5c7f240ef81e240fc0728f63000240e48eb87bb0ffe03bc819800b01da03dc801821301ae47f481b408b81ee022c75780e502e1022e7578157000240e407b9003014e03c481f80d701de03948198f630912475c07d87bd0f7e1eac4499211208a33e481b83892449000600580ed01ee400c10980a701e240fc06b8eaf01de03948198f6300e600048208eb708ae40ec02d84b30116042c7d5816d007a03ec04387b501e621e481b828b16324112085c0f720063abc0728f6300024104045845701de40cc076800b014e03c481f80d7017a02fc085813706863efc7f281ad05ed042e8199003206e0e8c8f2408b801602f40ab800782b64b4c7f240019d5e03947b180ef2066002c07680f72006084c05380f1207e035c05e85f90216055c0ad83d11fca40f407d97290962022c19783470002001c520903082173abc0ee80f1207e03dc801800b01da084c93087fb0f6e17e475780e51ec603bc81980d724f202240858485077640f2109c17d02f640dc09b8fbe83bb03947b1803d1f55042e00580bf0172094c12f8259203e40c40ee8053223e0922080c15f1f5503ee005873b0e6e1cf405f825304b20402076ceaf0a7e03c481f80d701ca03b407d8f63200640ec2ab856720823efc2fc817b0ef903ee07d903901ca3d8c02080f1207e122429f91f910d621ec3db828481f703c481f80fb096e12cc1fd9044820351b481840fb81f60cc482040fb81f63abc2bc800b0e6e1cf405c804d020215cc1dc911f230a4532080c00b0e6e1cf4189810b0ace4a9a07dc1f1206e068475780ef074603ec8aa904081f73abc077903307120a240be84e71ec603c481f85f900e624fc149408d896240f2005ceaf011a410400580a701e240fc06b80e501da3d8c80185f901f640e4244810107a240f42588212820303947b180f1207e03ec81c8489011a410407690030bf2029c06b91d70f7e224c27440fb81f640ec00580c1077211142b040fb81ca3d8c0769003011a410400580f1207e02e41589039009a09542408485207a16c4b2b85b51fca056c0bc8341027a03ec080837d1f7e15a4bba43418fda224c915425581e240fc076900301ca3d8c046904104aa4a0a142c0e51ec603b41429002856303b480180e51ec603c481f84892506223c43290951f550236005808d2076139c7b18eaf066240e4078903f0912029c1a08fe50b6a40f46f5853f05610d06078903f091203b4801880301fe3eaa198d1551d5d0ac6076900301e240fc25980a701ae34b42f584e104ab22343db8254850b035c044920106bd03ce1ae83892ada0e8c4fb408d801603042ab844d28324e3a005c08d001503a6226855d0aaa4f9a046c0f1207e) (ReplayFast.packedGroup 6 0x1422044c13700df3abc0578f630082410481f85f901c2410c005903d1f560374044903b011640e4241806f0155022e22c808a8157120c84a408b815e06b2044c00100f63ebc822819f001640f4269808b01aa4314141829d206240cc9e988911cae22ac81c86f10772111493e404181120104053c0af0155022e0058001148e067c862905e8083410c044800b207a010481d84b900b601e47d580010992180c28484811d5e029c38c87052066411406f828b01161f0a057cfab02c20052055cbdf1ec5029e0bc817b08b5022e3db88e5035902262308eae808302bc02085571d6e134c21383c30a76048a020c55709a6180c22384272722450434485a4801701047b1808920063eac0b08015014e002a020c0ab092e40fc044900301ae410c2fa84b501c21204020808b11161384072ceaf01bb10c4a2e404180820e0c81d40d7808240ec00580af2d95010604490030156125c81f8fab008240e40728fe500ea03fc0bc815901da042406b80dd0102000414180d5033e40dc14b828f0512411481986b504da3b8c1254109811203940b740fb8d6a4302076c4b300b6038402290b881cb16d406bc0ab092e40fc0209039086612cc044900301c212047d5904301ae05fc2fa81af09c205644478fe510da05c48fc40dd88de02aa057c44f1d5d02ae7578a25015602242da816e8157022480180ab207e0384821817f0bea035c05781ae81af002c3fc808b1d5e035c81d844f21c1035e3fc808b01ae010481c87fd1d5e21b482180892006002c8fc817106f2001e0038fbe81af010481c84310866438481d40cd8a9a3792055c0892006002c055844702b502260448eae811714fc0209039001621a43eb91f92076155c14990428113022c020903900163eac044853f1d5e033481d92bf207e005406e848923f212cc219815702be21b47f2888f041e197a066ceaf000207c4005408980163eac0448fe502be0054053d2bf1d5d0226039800b1f5602247df80fd0b6a410c0c480cd22f20a0c053903b1aa6152c06b9174814f029c87040cd801602247df85b520863eac07e8041207240fc06681dd2075033621984b32106152c3f08873250102864528eae8113042486d40418662002e0058f631d5e012407280412072126c2228088808302840ab80411fca033482181851f5603fc820924922b21f32050c0e500163d8c75780490002028424b849b0a7a048a072c00b1ec63abc02480cd208641047d580012076150407280a10902125c24d903f207247e4b71909481cb0334821904120763eac0208fe501fe002c7b1815704260a1481c40cd9d5e03340058f63093640e424b903f090241047d580e520764254430886510d2223c95292831f7e42d480140e5819a002c7b180e5013a3eac820849b207214ac24b903f087214f424e80411fca03b42288b9681db3eac00081592006064c25140e59f5641040058f63019a126c81c852b008a125c81f8439090201047f280ff0002039404f815724921f5443383dd0c7e4b1c17940cd80163d8c0668de51d5d03360058f63019a03960248eae819b033481c85b12cf23eac0208fe501fe002c7b19041000202840ab92490f9a1f04076900301ca41acac8813d0302060c7df903724e648ba076cfab208201047f280ff24921f4407640e58db21a640ab85b11fca0204000816f26ca133c0c9860d047240c494890371f5e0e6435d829504b64b3c1bd40cd80160a147b14041808203ea037c865111e4a0a020c041207e002c7b190410be20334072816b200605fc07081af1002224c08c903900de23e208cc0e10be205fc0d78801112610e447c40e5819a002c7b18041207e3abc82085f10b9e3eac512849b207214f429590fb175503360058f63008240fc7578049208217c425a80811f5600040ab8a250902126c81c80450a5610e407284e1111e21b43ed88651142479c98283db07ba164481d8fbf075a040c26692d7019a461418e40e5808240fc0058f6302ae038c8c490328083002c7b18497008202be0ab80ae808316dc0058f630b6a125c02093e3015f28947574041a6ae00040058f63092e41047d5917b0082393c8ca94e1207205742959067176501060058f630b6a410c24b84c5208202040b59633200605fc020847f1d5e1a6414180491bca00e41298239039a3eec81882332c6a0882020c5f31f560eb41dd83c1207240ec29584350a8202ba005c00b2006039482183a10016400c7d58161002a03b43e8825880173abc02081190896002a08cc041016a40e426690411f5640fc00a848902ae057c7f281191f7e03ec06e84b50a86097a05ac00128ed0106820903b008240e40ca903f086e0a8a020d03b2082046c0348fbf0a8a3eac2958435008202d2034d0411f5600040c78069003e01340989039266e5c9208dc43108be0a8a05ad03b075e3eac29581a1007a389c07e85450562059ca3180b50235059e295803d10d621bc43187cf11460f6c924858f0b8a12340b385fe85634c1487991e6854740ec8208fab207e005406e815702be3f9408c8fbf0b6a410c2f884b306f2473a08cc5b521ba4ccc86c40e59d5e3eac01e9041000203640bf81610be649ec00a81af090206543fe903910da479c81d844b0782133428494892641035e06d8eaf087a40ca053c44b1d5d02261dd87de802b40fc06e8fab007a))) (q (ReplayFast.packedGroup 6 0x4d842f283e5077a36bc2d280470d2e27b40448675224201846068c2f1862308c2be8c1c81bb16fc39e96c726f5020636e878908de030c04080dd2116067cb9e40dd81ba11cc06185b501021b7407091010d3503861409643013608ec01c40dd818611cc23785b5010200cc00f82e9246a3dcc281879b0f324c4453a92bc818727c406194cb13e21b7478885bd0b721ce439e851f2626035c04d928700725aac06e82c304ea59d49d281e3256903762de85b90a3e27c406b809b0dba532c066878881af446c36e84a91a9a37d47c840c3a9961b7423784730a06030c0a8908b019a07ec4b240cda50e00e41a281f52c85030eaa482db08e6532cadb834f047602d601c81fb2c9d02c62e1911108ee0f34254852d0106142c4b99202815f18b418381f703fe5bdc23e8038815b0d8416640ab901a203a04ccc5108ee1b5c2548231175a026415d832b04860a82053c6890a321d7434a94ff25b10286a14916521bd02361ae92ff1fad022e5be880d034d00ee01d839081135034602407b8bae3ba2037cf75000101a61b78d6880931a5400d40438c460cda00ac357056a0d8ca40401391de205c115400ba12e3352004cc2b2b4a4aac5a3400781860664089803880033abc00380b52072002c81e80ef207e000482084391f56011429591b48003001c00081f0800f001c801903b0012004c75792bf08be01a2009c013000e400c0ab80151ec6002485a8eae8027002400980072006063c8ed4013800e400c0008009031e523c0e04009a076001c80180011f7e3abc004854b0a8a410c820922702ae465c7b192bf00290026004800b207a40ec0098a030fb101061a294f08027002c81e903b1f7e0024020924d08620ecc25c8eaf1f5603f402d80790002049484191192dbe0bd48218fe5206e484c80f8043002611a443e87a703a2468c8184013800201f47d7800b002501067d580fd001640f41d984b9000221ac437887b21e211a4092908322325b7c17a90431fca40dc03e8faf0027468c82f40099f7e002492e903e80131204005903d000e400c24284831ec640e4028913f020a055c7f281811f5603f48e881811f5640ec00390032b4215140509040800f001c00980a6800f0024009903f0bea0384005903d09763eac21880072076010481c80450762120c2708eaf111e113c4328fc12081010607b80078862004c0578f63001240fc2fa80e102fe002c81e80010766001c81c84552082150450d886f10da1ffc447808d24c1001e005903d07660024009903f0bea038425d848309c23abc447800710da286a009c04100261174757401380923abc0d68013026e40e4005903d001212ec0bf80791f5603640b0848712420222024c04103423abc5178174808304dc81c800920823abc7d5852b0be601bc44f8049086201042c74049a08201bc44f8fab001640f40048137207212ec757852b0be60ec4000807b0162163c453843510f640ec2338481090e012203dc5cf001614fc2a0903b19b6498a037c00b207a04dc81c800909763abc1d8800110d2217c0e591e708ce02c481d8481090e0104024d25f019a3d8a003c0090a8205c42a5800720810106225845d2076150482040138e321c1408040099d5e410c020800b207a002425c903b096240fc25e90450896432481c80130ace04d2009cfab208214ac005903d1f7e03f4a2e808b1ec500260098eaf001202bc06e8f6280133abc0858009208a010482080131d5e10c482184352076037409a8f630a7e159c12a8fbe80273abc004904500de40dc03d80ab00920a2481987191f56410c0049045000201bc81b807b015601241478ec103323f940ac80ff033a3efc0be8041208240fc05785f910e23d8c0799039002640ea055c0412082410c005903d1f56016c81d80ad207e02bc7b18013207214ac24180aa815b016c81d80571f7e159c8208fab2466112c93190390a7214ac507407b81c2037c0724049a086002482284d700de40dc0be80412082002c81e80791f5600043e488790f561fe406b8f6300f60124056815702b2027c7f282530332035414f903307120afa056c17d001640f403c88790ff202b493080e5a0661c3481f40d782fa3eac0b080af015a03c2004c0092072035c7b18137015d035e0728eaf001240e40379037052e010482090430002004c81d805b01ae40fc26491d5093e114c36f90cd0a11035e0be800b207a01e400080e10bf23ea49258893011b055c04692e480271114a2e400980824104005903d1f560f342958eaf0026002402d903b01163d8c06e80ab090640fc29e844b141d02ae005903d07623eac02294588117121c5034013801640f403c806f206e05f414b8eaf1f56004c06e8f6301b2121c044d6e50f85004e020904100de40dc757801301c2036481f8a371ec5004e005903d00f205f414b8eaf07623eac29580450f8a1f0c97587d110ca461c3fc83db0902121c7b18049144a37940ab8253015a49248198013279a1e8c818406f9d5e3eac0209041011240e42959043001640f4000806f208a291c7d78f6300fa121c50380ff1fc901be7d5808920720114821819f000201bc26490c520620684005903d0522022c7d6807d00f63f940b689331ec6245c24388fe8117002c81e90310d3e40e47d580012066117c417901f03a24e548ce88211ec61f8c0ec8481019a) (q (ReplayFast.packedGroup 6 0x3c945328a81125a3c9c00c8a8a81632a64058870f15222a64545816f19ba2a020b7ca990ee223a43a08f271e4a2992058ca990e1e1dc447888b511d2225c3f886e1008e2a3454887410d2205045328cdd00362a0454390b72b8213640588a9682db1e54532892d0cb214fc1c2816d0b9a36b454585a109f6185c0b7852e82db29941ac816d151605c67da817082db05b420981718d2a2a220b6c4fb070a1e5449687570cb214fc0b6816f233e44545448a8d0afa206c54b416f91be3ddc27d86dd22d2064c86b8ae509da11dc635416d89f65804b3d8f9f151215e42d085cf0aa22a320b3c51327fe4c6c0a5816707764c64a37958e82cf4d041d540afa4e202ba079c18d01e500563aa80148257148409541618db209fa0afd48f1441056eb888b2682b31b3c2ed4151805e250209bc6fb036504d69a186be824b1e7427840c5818a11ea091c62d1d99017628d805c82370d8ca33411985b22e4a089c6d3074d02e605c8c58821b0d5c9218361045e34342e7968d0272353c2de410b8da64d7a084caf708d6040c16d8dab2bfd04163628bba820343e400040ff9f622b4a00cc3f7003102be057810c81ef383c1ab8e7710a9022657b81ef154101161ad808880270ad4009403d807a011471c40f382d659a2078c455269103be240820481db0cb491d40e5a8060d7452e40e1a91e182a06ec68f1e4902563a886e90129035e00d964e819b08bc6db40c38d92404a04ac6290d8e334c330408f8ea2357a044c5cd0d9e1ea2040cb0b2d4229fa027c2b523950026004808122461e641d58089009e08d423b879b05b61c54aea809f017e2e649a1404f8012013c89140898012448c044804fa686013c38a95d481130b6c004808122461e641d5823508ee03b404091230f3250341d58009046a11dc02884730072022416d93fb2cf2077c97d8ead0691002604091230f320eaca06879b0f260f34004851307ee0f941fc83eb223e0914028808f20ea212cae3806103da2754299935d25fa0d7404a80c3019a382c6178cab1c2a34242e8958a819b14cc985906918262d7449788c281872f1c8738e1e811f448c00483f707d61e4c34b4089848254c2028c0332a65002600491230e2a1b7407284a900a202043cc83ab09be039c8bf87030e2e035c2058047079a1e6c3c980890186023c2dc803705ce142c39a87390a3237c42f181e103b61a0c066869101ba14cc0778b3081bb31c403040cd808e36bc8909411019a1d243b6953711d22ffc44b901b0a5a30642e88c16819b2cc4611841318190226004808122461c5436e87990756039426f80c1095201448bf911b0e061c5c06b840b008e0f34a06879b0f26173c04485e92376447c6f892350a32054c12381e103b6079c9f985590eca01842998b31019a03bc1f680dd2242038478b40efa36e4d7447096dd216221449c48e1e81bb19b46b640cd80c20f3406e83ed1de258a46b695750636562c60640098102448c38a86dd0f320eac07284df018212a4028911b008e0f34a06879b0f260d74b0980cd0b9e02242f4851923fe24a432591b728ce0022066d1230f36020438a86dd0f320eac07284df2c260b841ae84a922fe1c0c06b840b0f26030c04785bd0b725aac8a5850b0a32178c066946b07fa196c77240cd808e0f340f68655236e00243a4876d11d222ec44b80cd116e1924a2a40cd808e37fc0668c950a5903968918799079a02041d5940d0f361e4c23b84731a46039488f94cb197203bc87f81db03be19542db8df106ba46dc023800900c23ab489340efa81a532c9fd8cb881bb011c8db800881af348c8918799008e0f3404083ab281a1e6c3c980dd2996030c65c803701ae4fec0ed81df0caa37c48ff91b706ba018400440d781ba030c89180810f320eac3cd8793281a532c65c8037079a4fec0f681db0caa035a076c5b72b4503760e791230e2a1c5c0408799075650343cd87930dba039488d84df018246ec0a9808900720af406e4089a2461e64040879b01ca446c38a86dd0756137c06091bb02a634b428c80bf0e061e4c01b83e707720f7c1df8697011223b4a8c40dd81ca446c1d584df018246ec0a98d2d0a32011ca06911f0072255c95680dd1be21eb40ed81e704461d94a088061166230045ec8c31183a2f9c1b1941a81bb0eac26f961301ba50e2072d40d08de11cc2da80e50a32179c23b84730b6a447c9ef8765056d039695e911f069503760ef93fa8187448c3cc940d0dba11dc06194a32236091c384808f0d39035e6f8835d236e011c00480dd019a035c60f94112a6d037664a877111d222ec06e945516ae31944e7944281bb52cc3228b5b1946326c64887250ba2225206bc0cd008e25e4809813f0e9231a4a9f9454819b52846ff86c90d9a0fc470440098a664d74658809512f20022061c6dd08ee501c6dd88050d7a376c0a886f70d3a3e4449140959b46367ca9d930a81131d843ae86968103140c3cc80890102503406b911b0186025404d80dd0b663394845922d02a656dc36e82db019a07f49f9925d26c21a5a04ac7170129038659886e91861025606180810dba36fc27780d301121e64a0680d7013603742d9879b2b6e48b432a8153019a34149b089a90d2d02260408799281a035c04d80dd02a6446c3cd8095116256dc36e823b046e0d1c136826f00723e4406a83e7198a) (ReplayFast.packedGroup 6 0x4e243458b2a83074d4c3a085eb19ba060c53c956f28fe06220c1ccdd030606260048ad483071a6466e93530e820cbc0c188b706a20616573801b058e13dc287936c830733742f58783008e1494391817980362b9a0b8c00914d5032636487690e8217ac34c884301920d4c23688b7008e17140b88061062e2ae20b8c7410d9203241a988b70b8a17ac19795c104a646a447390b102e202c45388e5f2a9229b20b8d1a90e821b240648353116e239c85885c50bd6011c4678843281a144c7e384db0a261b243b48f2516562c148a9954916e62b9c2bc810c81931d04ae088cf11761b243a48769019246a447390b102e229ac0bc8809116e2b3c2898fc71e4a2b5c4848ad482f3094c1ab8ac900325b349e8958682e303243a095c10d92094c34c95a502e222dc67a963a82e31a64ad285c5019b002453840c98e8257041298699019229a4ad28ab281931a648d488ef1192213c03087412b82094c00d80191e6e0324ad28a7b0d0e29e2064c699109e01849e88ad481631d24a0585cf119e02c406481b90e9246b49e180471c0e29ac53d930d045e119434292ef2add032636286c915561a1455640b1837217442e787490c521ba48d480b111de1b244648aa7153a198428c93711d56102c96b9339153502c63a494ef235a11949868046809f07d414040158d1a383a009c01315ee26f40588afd00362b7400a8ab7028229bc06484ca802b006400d8add01622bf400a8afb00262bdc31689bd1296050466e82f91de60324b128aa1094e1d24027401382e2004c57e80b18f2600549b48afa802718fc8d4801311ce23cc0f690b110ba00649a18769002a25244a28acb06a24b7c8e18e5f28a20acc15c84c302fe1f2c46c86f10cb21a5a009d1a911ce42c447488430e920e1400a8afb0da600640098aa101622b2c1a8836125be254417d8aef0d66149406440b18c7e1da48d4801900262a8400a8afb0d621a5a00ac0b1002a1ba43448af881131b240664015802a419c0584015803600640bc808915422bdc362874315ba0ad400a8823156e2b2c0c18af50e52006456e82b50e8629bc66186b315dd060e00c8add15421a642f595a514de0324ae0959e82f31a3c058417180362b72058c0b115fa252c00c91a911d2050445d88cf15ee41a4b6686c50c4a4cec1e68aa103da189c7bc8b24816329bc57e8741003602c456e835923521d2447488f32e1621745778171071e1acc064417180362b741ac82af056a2a8466e8af70d8a24e49e18af482db11dc672931c823346a447390b10e9204643b386ad05f504668d488e91496390c08c86e72ab23c248f88d7d02da178416e81f503d60794a1c4119a35223a45258e431f7605b408c8f0882db27fc2e785d11afa09e46d885a3211607ec55e4119a8ce17842f58047235223c445a83692c920b6436586990e9227f44fd946722164bc414b8fa911b21bc48d8889c822b1e542d0902d0e6a14445f6877a803305b4aa48a8700321acc5484019822a2a6400c8a932352239c85888e9016204640048a850a4a397c96f8a810bde408a0b6c1151532046400c8a93151605b436993211522292c9a9416d80322a4c54586cb15321d2454b862526764ee40f683cd00522ea208ac11502da56dc54585c9151a16849ab416d822a1a5400c8a930f264da454b86250d8a403c544811900322a4c1ea93ec822b2a44adb8a8b0b8a04543448a94822b00645498a8b023205c2058c0b10d1202c408a8dad023200645498a9920261b2c3628a8b04122a5a058c1151b5a2a3408c801915262a540b68a990e96404c5bc86c315161acc38793131522006454991a911e6217447888b50232404c3668a65150e02c4b9690b71f0e3e241c785d306c905b654a86951512006cacb8a8300322a4c08a8a8d07ae36b408c816d1f6a369c9858a8f15161b3454b8a811baa24620b6ca8700322a4c0b6836315225cb47124115822a2a240bc91a911d2006c53280b10f32046400c8a930e861acc9b48a8b2e162a5a058c019152646a4479885d11e222d4477887511d2221445d8a8714ca2a445eb929b01622a2a0bcca992b2e2a645418179022a006c5438a8914ca006454988330d122a3c54a836302da2a44b9685c70ba216044884179822a44c45f64115822a1a5454c4115822a05e408c801915261da408183272352404c47886cb116a2a2c9429209151e3ad4548972d27ad045634a8a9902f203c400c8a9302060b6408a417981e229942e6883f151504568d488e90e92046400c8a93125a46b481186cb15022a2c08a8f5a82330064549878102f2046454680f103062a648d488e911760614532810306aa0d640c44185abbe48ec29e82eb072d046629181790f020064549818315321d240c28a8b1752107c4b58a8f0af246a447488bb1dee2a5408c90ee830b060c54c8019152611d40c28a8106ae0d4c0c4ca8719ea2a120c2c183153200645498475235223a446788bb0e9205e43c0892d00122a141a88355150e29941938bbb04321d3454b41838d2a05e20c0c7830ba215ecade417980362a1c1a88a8506b229940bc83571502565c5a7417d91761ab4324417980362a1c1a88a8506ae2a041ac8a6501262a620b7c58b265500664de868f003216143488a8880332a643b8801911d102c60048a84803302c45488a990e820be466e81f90402))))) (q (q (q (ReplayFast.packedGroup 6 0x71401686e5090219640f6908b0382354477c90ed03a63a6c7498e911d12397443f41d3a002401c8029009206a21fa0e8c12d05b208420e7c1cb0dca0b6483a81cd88321c4c50a41cb8a220b649cc80911d8d070626a94ad2cba4cea0dfc2d90cd650ea07ccb830a7501063b2812d14ea0104192409185b24d1203fc01d0db21e2404b95270122058444140078db21d9428882d905362fd40df863b0c5a18e4a4795972c9e01fc737812d14ea001c2da80f9064a070435e96d1262d07061558153292903e69f584010d7901fe2888bf50c7218b416c81bf05361b643b2948f2b2e593c03f802d025a50d45ba859508523b3c06896d127d64c5c192407f8a220b6414d86d90eca0df403f97130e0e0a52079c45526ae04b428e8f4f14ea072c6e3801f006600b401a8d190eca527c21f81c1039a523c220819905ca487c36b81cf24a203e44c680f281f3066484586d7033203e406a81d104720c9413e840109361af20e8ce651f5e16d435e40f38dae03cc25486b71101073e016801f0a3a00d40968f4f006632d4194964e839b111422b949e8397007c019802d006a192c68c41c1883a527c4f185728373338caeb8b22836732743058c96835f1b6475f41ad8caa4ec20d3c06d00d60304ba2419da4ba149a0cacd4b06c2362a0c9cdb91db5063eaa294d30d96378a0c4c4710ed2196c0c48f230af246a447390b10f32140430b85cf0f1a1a2c79841898af24d5c58f418594ce2a7c0d48aa8820f041c5704183987e182c6224171a8023de2091c3570d9a2094b8f902081b7038c06d8e3e81e703cc0b58f76814f029c34480b0814f029c56686dd26be02c2053cad7014e15e40b88ad3016217140c2801309ba1a3c56a8889269e21dc23288c115a2048c96c40a7816201240538183153a00640588ac92b1644e455940a782e22b4c05885cf0ba2029c56841858d2a02c20c1d067016105c60c18ac902e202c43ca93652cb5060e02480b082e302c434a8013016226f456a8183159a0f540b886d315b24c2c2e485cd159e152453541838dba05c69ac80b0824722d42e78bbe81cb56cc29e40b181162b4456d80e511e222d405889bd15a63d1c2e880292ab22b643738c85159a2efc34880128163039447488bb01162b54058817103062a740918ad705b20c9c00d943d0ec61f9463c909e830744ac0b8cad501ca23c445a88e901162b4456d8749127a2b240b88ad31e8e174401494032ab23e1c56c86e714d6060c3498acd149617141c3418395a6039456d802915b223a445d8a9d2cb6048c5258ad704122b320b8cad501ca23a445d881b15b2153454e8165ad9a0062091ce75003102c607288e72162022c5688adb109e2acc30586d31592553c9908ad28117048c07288e901622b340458ad515b61d044de814115a629ac7938cdd1539048e045869115a903968d48ada8163022c56a8adb01622b6401489bd15a502c60458ad50c5a2b6c66e82f903f211dc176408b95b646a447488bb01ca11d416c808b1e16144417883cd03da2d7c322408b95b6039405891a911d2233c45d874901162a74091810515b1048e0458a9d01760392045cacf15b603940588019235223a445d893d2d9a57dc56c808b0025039600c8adb235223a445d8acd0246039454e84fd283a004c1ec95d7159d048e56d91a911d222ec3a48ad929665bc49dc81ed05322b3a072cacd0d962b6c8d488e7216223a445d893d0db20394559860b15920cb410a837b28be08640b286e70c722b3c35c83d9077641b2072cacd05b20324567829b2bae048ca1d40c98d9622ec1ec90ee81632b6c8d488e9117624f4535810305b202c4566815d0d961dbc0f68a9d29664ddc0fa81fb15b2074c56b40b195b6040c058948f2c5d02c65358adb235223a40588acf0b963d5481186c5153a2b6405dc6b3123102c656d8a6b0e9202c49e18f4115a502c636186c50d9a2b6454e9321123100a601486c50d8e02ec072817126a603242f58183153a02c4aa484a1153d060e072817100521b1466e8ad514f246a4479885d2536552457340e580120394014417180521b1c362876902e23c945824171801200a436287810d3203940b88e1915aa14940c24171a6a6032401486c501ba2aaa072c6c70d8a02ee4f38cdd160900a69a988cf11761d2405d94b303da060c0b88bbb0c624d4c05d88bb030652cc0f692890c4a19041e685eb00523de40234029a6a6233c05d88bb0e92060c0b88bbb296607b43128641079a1d0445b80e5005206244ca8acf06a22b820c4cacd06a22b7a072d353119e02ec34c884f11761d240c181711776189432082e103120f640728975160106260b89353119e1a6405d91a911ce42c442782e10bd6052caf6897506ba0ddc5b191a5161905c634c80bb26a622eca5981ed0c4a19041e6884f0e820574a1e818902e222dc004962e82e3171c0b841898e920cbcb178809278629cc5368d7b1b41060e9a988bb0d3202eca5981ed0c4a19041e6884f01921d042f581831c0e22dca1e963a83071da42f595a5153a50f40148a9f2e9e368205dd35301921da405d8aab1e4a4d4c06480bb15561d042f58e07116e4f44b1d40bb83061b7c9a9874119ba2c142e288b7031202ec56a835126262b9a0c4ccdd2352239c85893530e82060c58285c5116e233c53c947f06b22b5457382db0036) (ReplayFast.packedGroup 6 0x213c081860b03ba332437592391a25077642781030c16107c66592390dd634520ecc18101da05f423a860b1ae6107c58740ed8c1603e40be847502061da46b880ed1b1226546be41818302040a0bec10302fa0606305876901d905f607c87490eda011c08488e7216200942b7847502fa040c305884f032e060453e88f310ba28ec0ec418188ea182c51d8ad3234a34ca0becc7f1872553c63e411998f6065c698410988ea213c081860b004a0d443a4876d11d2239c47890b1116a04240be8b0f0232065c2f091a51a7d046661d954f191104261a8810918fe065c569410986a204240cb8d31030234ca084cc7b030231f207cc1090232575c0b0868b01f105f636583d9132a05f456941618d96531c1ec87690c1653cc4738837113a07b40238475109e040c012863f20260d440b08c3b032e32f20b0c3512bfe0b3c16d963d17dd03e6aeb8119021203e408180470d96182c4278161032e2534569416182061b2c427860b132a065c4a68d4481f3575c023811902121b2c081860b004a03e46478c410b120d8ca9b913d2b12315208cd5d70c1600940b08c5f161e042408c884e82c30424365860b07b210344ca868b1b2904263b4860b08ea213c08180250c7e04246b98c5d1992575c6b785890ee2239c85886eb1a2648dc2e784231aee5af43314109abae0424012868b0c16040c23a81c1109e05846eb8ce729e60d8c47494671086173c37593711a6204e466b416188ea213c081860b0b1205840edc77111e621743758a3b196e07668f8913d19da470c0e7c6e70b9e06841578fbb039d05862c4877111ce42c4081884f06e642fc37385cf1f7636c413c85a3012e07ec0b08aa483a70abc0e7cabd2306168a0e0cc3918f646a41b1858911d244f442185cf0a324c6c9b8881124ae312a0cbc2db05810426aeb80470d1601be23a8ce906c600945138a2b0c161da46f094f328ce47c447984c30dde2174084878107164b6c06f817f105a0834196806e8213404c44e835103da4d0c56940f988ea009463f8ca11b9610341e683d91d0a2c3a012c0e101f246a447488bb02120094366825305b20edc1e340f9804a04241298769019b0cb455f4025a35223a445d86cd0e9200941298903235a042407c8197019a2cea0cbd1a911ce42c407c86cd032e2d0459c81bf9b4217b472f4197a35223a445d8109019b5a0ca0e402581f2094c31f8025010a03320b3c00902b9009608482530c7e1da401295a502ce575c55f8f0b26860cb4af283e507f21f94976416784a6569401281090a26246c0a58319170a447a09ac16726910426070810901f2094c0df835706a6065c09a8ad329ba58fa0cbcb8b17122e1a09ac0e1021206fc1ab813f0ee223a444b8253026a2c3c6c48333075635ca09ac0e1021206fc1ab8253026a35f44ca83ab1ae104d64ad940282130424a4781bf06ae0da40df835306ae18fc09a866300122fa209ac10905b21b340f794cf0c4250e2084c0470d9a094c31f8103109e070408481971b5604d46e88d3717b50426305876906ae55d44278103008e1b34129863f08ea065c6d581092bfe26ec16d932b2c7d072e366901283831a2c0cbc60b08ea065c0dfc749008e1b348d641978d9a18fc1ab8197113a07bc33141979b2a360c4ca8d7681f3055c08186cd01f207bc1ad81ed2026055c0ae835b0b8e50f4b968bfb25be05ce0048ad281f3055c08182530c7e05cca4780f882e7040c1ad86cd17b6171c023943d02ba46a447488f311762174a5986430c4205cc0c982271b2d05ce0238227185103e61ad86cd02062f6c44e8dc12352171c02386cd11d223cc45d885d0c8618840b9819301f236520c9c123238905ce0238c2701f3549c663408581de07b404286cb01f205cc1ad833882e703e407781ed010a05cc5a08b8b06ae0ad48d4826911d105ce07781ed0d96227408185c5132a2f6c2cb95350ec63e1207cc0ef03da021408186cb113a03e45aa8b590e9217144ca8763235a3e142cb40f98d9603bc0f685cd17b60d6454f40858902515407c8b57193e31944e78ee115ee05cc94d838d18a60d748d48e5b11d204e43f88085240505ce42b88eb29e61a2c65340f98d9e1204048d529075101fe2bc912d094d019e33c842e809b01340038511065a019c03f96792e0901fe196901480cf001c1968e6b2691013eaeb801a809b44ac288804d02e60274aeb8f412262001c196939b2c82024407c914129760bba026d5d70036144429d8f41000e01f4aeb807f00ce0134048804f080603e4a928d0b1a21013e7a085110dca02745bb8d0b009d0136003806122623d046dc8091009a0636372809d2702342c4e4932f07e9024689895d702810136003837b22620cb4288853b2bae100c0268eda80cf44c4030832d1e82144429d83cd004657a41f48def012205d44e4818d00ce0e040c991312c190246041801316162cbc59485c50e861374a159679124d01fe89885110a76575c9b28f25012201fc01183bb0e06138a03fc5110a76575c03f840281233d0448c40419d1e3a5c21c8e94800f058c00382d90122010474287650a22438c2ca863d1e9e04b47ef92e88083024402091310d2d01060b181fb05b250ec3b281630a22438c0e581cf037e04b419286e517420e540e8804b005a18840489131000e3d0429d8fa10082065c0a9944923e6)) (q (ReplayFast.packedGroup 6 0x3f447f880e703821e2424e80a3004633820e0c07500ee1ddc7f5416f80ea01dc7f9879320ce05bc3558788837701d403b8a0515a64b2c0c0c75102fb1a244b0416f89a21b9c79f807500ee07cc7f781670bea3f440738789093a028c011847e82cf01d403c8077140a2b4c4db8a53268e1b249fc86a482c301cc03c80771eda034c26b84d31e5625847c0821b1ec904fe500836113c1048e9a389da812b419c07c93590d2a1b7404a40a1ad0a4fec1274095a6b21e540398077012a166c1e58bed05e60bbc39e82dd0ca64b1c13b91830c0e16e471986af1e3102569ac86c300ea01dc28b8123030202546f280a102ce09cc73d40a19bca05ac344819d2cf6343c01192b8812b4d6436185170246060403b8175037649a40b7817d014204fc344819d02c22584205898f012a266a0c0c65107fd05f603c807302de1abc71e416f80e601dc719416780ea01e4740416192860ad4498413f80e638d2091c07300ee27dc4d58a89142228341ab82b51446122a08dc9a10eaa34ea084c9d71386562c4c44105a5f2235441586c5133a01cc03b835b07e503e6024896c81df523c03a8079235223a442188cf01f20cf485487810d4e03ba07cd1a911d2233c45d8e190a06024c4f089e90dfa04144f740ef940224645044087805a00d47ad87e480df01bcacb8b3080df0b64043806f01f20be4084835d01dd042604380f905f201bc8f886e72b4a001475840ef800a0d22037d1a9023603bc24088f310ba23c445a88e9291e021ca9a806f0e823d4407c89bd292222dc367948520f6328431681a91de604241c7411b80122c1a084c11b056a32640848ca08237308461381098b064122043cf5105b2071c004815d03da07d40fd81090e921db447488bb2966021c0768dec810f071c004815d03da04243a4876d11d222eca5988e72162337416c82fb0c4250e404387671c1904260e3800902ba07ec0fa8cdd00de3d4416c8bc12926379c1ac90130d8e042208cc54d1c2103e68d488f310ba23ac474806f291e048c07c8a5d02360d74a3385cf0ad60462091c1672352048c47488bb0e9201bc16c81ed027e329c64c94b30eca1464a1c8cad24a2188402988dd05f6416c641413f965646a4479885d11d21d2416c86cd217a1884a1c8c2103262eda091c009010e46a4479885d11d601bc08d813f155a048c00c413f8d961b346414123a35223cc42e88e9056a47141ab81ef02461ca41348ba4823353a408c411b8e8230b46538de71c1e01141ae906f1781046645d95a52a6a057480981ed168a52cc6568193178903e61f195a4810f00248d488e900de1d04a478f5105b203e40fa81fb038e021c5e08de706b25c2c084ce1b01db08fc6ed9324810f523c03791a901f207b429f88e91176021c0c480ec81f3024c0ae40ed9b9252cc3248ded079a0f64a028e0302e22f12043c53f2352239c8588769047e4bfc36c835d173647c42e786e7028e05740fd94cb052901bea478ae8807f001c2d69356805718fc3b4860b0206213c23a80ed007e01bc365802b009a144cab983cd237a494c043846b01f217142c684dd0ee223a44788885116a124c06c860081f318fc07687690c16213c015803f08ea0134289957324a646f4043806f0d960f3420686d919ee2b4c3b688e911e622ec421885d0c9207b407c8d9529ae340207cc03f028a040a015c06f0d960094081803f01da00ac63983d5081a0514650402b80de009401f80ed01f230dc4598749005503e6305874f005622cc08d8c5a8057173c081863f01f23a7c01540f98b8a1b2c1ea858d09ba1db447488f1110a22d4249966501b3020c70b406f804a182c081884f007e03b434c815708ea01bc6368c3918fe1d3c3b688e911ce210c41b80d901f2173c74f40f9804a182c23a806f18721d3c3b688e7216242fc62e40d98b1a1d3c62e8c4b1302481c66b8e511f7a557c40e4087810e3be496187a0810f08fc36c8915143245f435e406f807e182c2898769009a03b42d68536807f03b423a804701f200fc58795c5010e33a45158da929ee162c0b788e911ce23cc3c088bb112e20dc42e852d0e561cbc037811b06e65264ae18645220e19642618962810f11d401f8b0f01da5714023884f004a18fc36594c702de31cc6e186b1005500fe01f899501da11d442781030c16009431f808700561bac6364087807e0f5c2c4877101f223cc42e804726561e046758475109e040c3058025010e076c427810306c647c408d9499039e570a043c1c118f900fe07c80ed08ea213c081860b004a00fc6d28ce7010e04647d38c0e810f163423a8ce718f6213c6eb86b10c5e3dc4698403f807e03e4076884f004a18fc0158c6f02c21ac46da403f8d9603e4023810302ae00942c688b307aa13747c98771298e042447488ef11e214fc45d888510ea22d41e78649091e124c21d96650976036401f808725c6106a07cc04701da11d4427860b004a1da4aba80f9027e35bc6658d650d9609ac3a784dd081a1dac6c188e9110a2554247413f88ea213c081860b132a31744fc8cc91ac61b643a78d39137633ac3b5872b265635c447487811176210c6d882790dd619148458d1303da0db413d40f981da182c3b49575008e11d46b98f9d2d722c3a076c60b01f205f40c0813f01da11d4012956911ce42c40ec81dd18ba107c62f41dd88ea) (q (ReplayFast.packedGroup 6 0x210c41280f900e601dc1ab810584c20ad408440eb81d6210c41280f900e60414a12810981f201d403b898f00124d1c4c4410580ea210c07c8077135e4d1c00489a481d7210c07c807500ee042451640e791ce42c400180f90e8203ac08285c90216039c17c89b906ae5cd2073c82503da03bc4dc8075104a07b4077848110861fc407c8077268e2694073897125ea26f44db40e7814601c4073410b8902210c08580a301f20e14001807500ee0be40ae86eb268e27a2085c8430216028c07c8385000601c403a807719ba07ec0469433268e1b9c4f496f71cd1042e03a8843014603e4001807100ee337416c81f503f64d1c07689e8820b20940018a3d05f207b40778cdd136103be07c807300ee0d5cb9140eb910a210c41280f9000601cc03b86cb01d603bc08189cb2156277408289b106ae099c0f78990820b028c07c83850dd503be001888501d61b2c479885d108603e403a8077268e277407790130b9a33644be40ef814603e41c2835706b226c4375897c8147041407780a3146603ec4748885021603ac51f410b820a03bc0518a330d96000c07c838500c201d403c807300ee22ec421888502160f34206864109222584310872d0f061d8c19e8fa513dd042e28988851176042c08280ef014628cc365800301f20e14030807900e6271450f934f07aa25845b887630de62612085c10501de028c51986cb000603e403c8073004a294c4df89950b8a042c51f877111d21fc444292f5092226141e6817081470414051800281df041400180a3020a000c07c838500c21acc0128a53137e042c3b888e7216203bc51f8007148a333400489ee81df000c08286b3004a26fc52980f9070a0184085877111d21fc497a8985013a1b7403b948d1b9e1cac393872f01dd042e00180f9070a01840c48589000e28fa082c00301f204148d488e90fe2296c4de8a5325ea03744c241058006234400180f9070a018408289610ec61d0403a807900ee042c3428a2d23521b1c47486a7108618849a389e905c234ac51e8b9d0b92260c45b8357012626e2085c003020a2584342935301f201d403b884302134d1c00489e8820b01e403b86a881f303e407dd1a9000503e64a1800311d24f4407088cf01f2503c52d40f9803601e403b86a90d162582075c07900e61b2c9a640e78622246c77340a3a3524bdc97c40a185f2000e07c89430006028c49840039256000c1ac807500e601dc15a80a101ce09943bf81690fea216c8e240a1800606a44ac80a103de26f44ae40e7905221648e240a180060ad41ac807300ee098441488590142112449b40a181ce07b478d80a081cf02843af800306b201cc03b832905b21a3c344896101ce1b3431195af0c85039e039807713320ad413088271052205442c82252a3e0e2a057c6d90f1102a63a18df28007000c49240a3a0ce0286001898701f2282c0518a5725ea1fbc42080a113e61fcc46687f70b8e0d6403c8077001228d40548a5f0db602bc53186c701cd02be51a87ef108202844f987f3110e20a407c8a0b0006261c1ac807900e601dc057862d13821b3c133944702b102a6001898701f2282c0518a5725ea1fbc42080a113e6002451a87f50b8e0d643a186cb11f5028e0018987137a297c40d8a63020a15344e040a181f2282c04ac07500ee4d1a001c96d01f2025483380032b4a565c006c2db179d000eacb800d20ce01e41bd80a100062b4c4d289c306ae0d8c714807900ee1e4c9a595b726d227a4a7489db13de18942e2932c8007419c00680a106f601d403c807300ee4d1c1b088491ff23dec714891302d63ecc808800303021e42001c07500ee4d1c42489130b9e000c4e88ccd25b22732001c07500ee4d1c424884510760d840ab875505a20d4405480030146011c2f78523040d028e2048784814301d44d389d7140a271c1a9836b23422124489912f2472173c96c8a00801b419c03a80a10b9e565c00689a713ae271c1a991a1237e48da006d59706f6003405085b50b9e419c03a8073014604241b08f4504e64d7a051c07500ee046c4d2400d814216d403a8077001a028c1948fea8147275c03a807706f6271c1b58fec801b02842da80a70b9e01d403b8d3b06c21d443aa87531fda0dec0cf837f054e3fac7f1830b001a3ee2050c93b00ee028c05080eb2b2e0dec4e3836b209d03ae051807700ea060469d40a3814605f2073c6a70e421e12051c0a3027e565c08540a3814603ac050816b0ea201d403b959706f6250c05380e7259503ae05180a101d61d7432c807300ee03ec7b4837b0b6e3d9c3cf8571267216749b340fb827e03ec085413f86c6474a085c9c706c2270a07dc07300ee0ca47b340eb81d606ec03a80770ba21d444f092cb140103ae32c966b0142028c075816b01f61e2c073c0772016039c82685f502161ba452940fbab2e0dea075c07300ee3dac32e8f6101d646e47b440eb80e601dc09f854b2c563cea050c0eb20ce0282075c6af26bd028e83380a301f6419c0518ed100ea042c126824f01a600dc0f493710eb62584b3580eb02de455c03a8ffb02ce174409f416fa2ae3b4403a816f0cba1e2c7f3416fa2ae01d43c58ff681d73ffc7f4865d1ff9039e262849701d61a5428440a380ea01dc7f9816f021601dc03a8ff50146294c374817c814701d403b8f3f20ce07cc7f785f50be2) (ReplayFast.packedGroup 6 0xbe426a407b80da030403ac075085101de16c855f2eaa19f4b6a407585b243b42b186772da901ce23c862b040500fe0398e2d05b24ae43e9803f21d901ce33b92b880770decb09803a809f0a6c75e404d80f64d9c7e140438086130c25a909c8087426c25b90a0807f1ce428c8ede804f09c44ea4015808600540398027164201340138b2101ce01d400a804f014e01cc5768361124e2c5c01f80a310ba246458580a92cde2cba01fc74501ce2ca400a80750db2013c053807315da0d84493803f01ba2c2c59780a90d96292c424895f1216254445f8680804f2ca400a807315da013c49380a70a7e294426a8027007e037458b865b16162db45974075802a013c053807315da01d458b8027009a2c840218b2909aa294203acb3300862ca43a28015009e029c0398aed06c2249c03a8b2f00ee1b1401f906514fd01d6039804f01ba1a1426a8b310dd2023a021c54d002b013c053807315da0d84493801915620ad403a8b170e8a0054597804316661b2486389bd01cd010e00a8b2f126a010a00ac04300e62bb400c804f014e2ac41b0801480eb010c0398aed0032013c0538ab106c201d4597801583de1b3400a808905be2cc4599822d0c660a8203ac04312de22bc1fb8df6808701cc5768019009e029c5588c7710ba215415a8361124e2c2c3678043165e01d458b802714fe02042e6947f01ee1c7c116881f2902130459940758e8a49d2021cb0b00e62bb400c804f014e2ac463b88550c7e0c5402185c9162d01ce0398fcb166101ce3cd936527a22cbc02780a72a922c2c558804306a62de458b404f80122c2c03f8b1701d62cbc0278ab100e602547e58a7f16620d6c5bc4073809e2ac40758b2f161601fc58b85c905b60064576807306ae02a2027d34305b625bc0fa81fb009e03b4599404f83da013c58580eb165e1b2c03f8b1705b638c445c90b110a24e24059404f80fe2c5c58580eb165e0f6436585c905b6006c576934303da439c1ac8a7f009e20d403a40eb85b64d144de8b29161601fc58b8ab101ba29fc1ad85310d222bf2021cb2f004e010c53f40a394fe2bb426a8359071901fe0138a7f1616028c0758b2f137a1b6c594931315da13541ac838d10a6216c85888b5234a2c84b8d801300fe5992051c2a90a26009c16d896f06ba0d2c0a980a3137a1b6c90e93130d222bb40e284d500260d8c563939728722cc42b28b210b5a053c80c40a386ba4bf4585802714fe173416d8019165e028c5768359015201cc558854d047e01da051d12b281e028a075c02714fe2c2c3a186cb01d6010e0218ab081d7009c53f854d22562ca48328aec81cf345c013804680f33cdc46288c9119e243c9c4407585b603740278b2f2686051c35881ed0dce187c598404f8a9a0e1406e8b2f007e2c2c5998077124e41bc1ae906b0c4a009c58b83d90d96013c59894a90dd215fa027c67f004e2c5c1ec86cb12de18d417881ed03ea191c23c88c11642196c44c8332807f552457686b3004e011c4b7803f09ee39e411883bb043203745978b1700ea0e141968143124e013c9858b32809f13dc23b8230807f037459786df004e2c5c009801b15da1acc59480470f12002405389270a9e28e459086fd1665009e4b780272b9a51e41778b37009e1acc01f404f804e51e400d8aed12de3c9459780192b9a0bc455880731186059473a8b331b562cc2013cf25165e2c2c36580a10026006c1ea964f03da009c87385c51652153440d8078804f028400d8aed1e4a0d5c4938ab11d0e013c0b885ad004d025600d801915622c2c31f81ef281e2ccc04a80a3037a1e7458b8e31118222649988501164256d419940b38d162cc2021c01903de2c2c3a185cd06b63494576801b0d16010c59840a3965e006455881ef16161d0c04a807914fe3494576801b014303c49ab407995622ccc00c81ef02be2bb40448078812b2ac403b835b06a629fc03cd5a5014d01de5948019161617145978b330c4a1b143a188d7117e01dc58b8079156207bc27e8ed515fa0f34078936280f32cbc5998b0b00ee2c5c759804f809e013203bcb290b8a1b143a195b880eb0f341ec950d161501ce0f786cd06ae0ad442e882b18ee0e2c1319387014d01c62e986ed1e11019e2e381a50baa17f2007c32d0001000e00188e901f5000e07d806705b60bc4038800300ce003c42188250fe203e4039807703da01d403c835701de041203cc0f9136e4bd44b840758f2e028a038c81b0145000e03380a3001e03e41c280030ed201c497f82db053601d4ae390eb284e0c34697407580ce003c0fa82db01464c940a99679014608fc16d973705364bfc36c80711cd213ac15583030f11019e00187690162210c04a80f8801f039c05080eb021201d405186d900e211dc27981f503f6140c9bd960f263a0664085922125ae33f400786fd1a5a2d9c2f4869d02c244cc35e400f81464c7423b80b300f201dc9aa85dd0c0a18243068067095244cc82c8fc520aa415c007900c8217140c05180710e3501d642180a301f201c403a807703ea07ec9a389db047e0b6c6f4410980ea210c05180f9070a000c03b810902ba1bac0914109814601c42798109204a11dcb079705021e0bc2084c0a30db21e2403884f3013a1c2c34940eb8142337400140a1814603ac31680a1021226bc64282a1054a00249dd410983da)))) (q (q (ReplayFast.packedGroup 6 0x23cc42e838b0a9a3d32007c1030cb21d3c03087690eda239c47990b110ba02542c385f702ba2d0c733800e812b1d3c3b688f310ba239c41b88ef11920d8c8f886ed28ce29245dc835929b20e2c0d180030fb63094106963d05fa1cb416990830cc9023e06f817f0059022667180252af1021e3a186cd12f101062e980408103006c013806080ff0a240718040801f0834007407b8b165d7a03bcaab0d922cb2038d3dd0bf9019e3b588f310ba23c445a80610d3201ec7618c3d18822d240338071041601da03dc363041a54d465086f916b101de2c685c70352507c8498601238a472c36880e3133e00fa03ac91902ba2af46d88279211501564de8c5f1b0201546c18bf900ea009c665820d102501d64de80750d2a361a03acd8118be1b3402a8d8327922fe2039c02700cb206c42740558d12361c02a89bd1b021e64345802726d2213a02ac68900aa1a146c040559b0e00ac345802680a7411c626405180965a2c32b40118cb20d8c106810120e1000e0018010809f000c729404380065132020c00323bd00fe00187ca807b000c05b403580062402016c0031059009e009803f264200d48938051009e010401f85eb005a009c17a8787137a1c0492e87112296070c769827701b600f4187916f0ee6141c07e80430c0e183c1c481208087000c144818701fa047482984bf008500f60288027005a00fc0278035137a1e1c89383290e02452c13b925d0e223b4c06d81c3007a1b7c3f2881b0082014c00d868325a21ce402c82870a7616ac29f8065023a15dc02a830b25f6141c3c5818b1c760e7c77f8f131d9212247224065838617ac30391cd0c1e1dcc0bd87311c75015630e857711be0c2c00282ac806b449c01f83290069014e39a87650a7616aa028d1270652035a027d1270652006c9f7403f807e0106016802702c6012c0ce403fa24e0ca40168f8a806b26f434b402d806a1a1416c8027006a0bc4020832900a61d8c16c83bd035a169c7c6802d0d661c0c8a58203007e47aa020c0530ec60b641de81ad0ce2021c8a5802d007100fe00385ac806b0754094403189aa00be0c28025295900b6029802f25c2080c37281cc804f00fc0208031077238b416c801b005a009c94592e905e1009e01883b900360b647168027008200fc01a804f00e900d601683b91c5a0b6400d90e900a600d2016c3b9004e38b416c801b005a04ec0698c87256e0c92016c027077238b416c801b005a013e0698c87084a5c9a016c3b92ca6007c01682d9085218ac12e800700e6509a01fc031077238b416c803f2d02013c2b18bf4807f00c401f86692c2100fe0188041025a4abc1dc8e2d05b2006c063803e808300c416c804103be0bc2020c033077238b416c8041009e158c39f404f827603440984041805e00841dc8e2d05b2013c214821706420c940208eac809f00cc0178021004e0ee471682d90036321c192831f02ee085c194842b002a50ec17c8404808300cc0178021077238b416c8429084e085c83a8321080a0ca400a8f3305f1009e01380410c76013c123839a8083009c8fb83b91c5a006c020801f2d3a01445c096531a5204ec09b925480a35a7400f83b90c6618b476796d1284d009e1dc8e2d0036009c02a80510081015601383b905b2013c06084cd098e019402a943908550196019802123ee18dc90e81df1e361a5a02ac68524a61b74ad284de809f00841dc8429084e454c28881d6804f0ee47168027018210a4213804f03ea0b8a027c00705b2006c020804f1e3e3572013c3b91c5a006c01380d106ee52dc0a6823b0081009e1dc959723ee38b416c801b004e0d3c177964f2cde0544029806504ba100c08880070a6e1acc2d64027a3ee08dc06a9597077238b416c823b00360104027801f0772006cb27966f2266009c31e8403084a12aa027d1f705b2006c0278d5d2b2e59ba020d1f705b200fe97480359e36593a018c2d9007e00dc018803500460f041e183c500824aec690904b0ebe10b406980c101a2015497e8077049620c434b40778da63afa02ac03f078a008c16c8031006e0f0469080350786412c21680d10182034c02a8249035e094202ac003007e00d41e2802305b200c401b80411a420f0c825842d01a204c4069821b018201b42578fa3277e4aec3af801b05ea1a5c4de8141019607f42d684a703920554a14809f072606d472c8e711f6e4f3c1469742808300fc1e283c3004600d4018803705b2006c0208d21209610b4b3c8c8680830b6418692ba807f00fc16c80550182010202ac03f224e015400d928b06520b6403b8375099a134c03d930d0b5501ee21297550d2e19349a14077807e006c02a8c8705b201060748426807f449c01f87d300aa0c2c184832905b2006c17a8077017a03440c8819f06ee01b421388fd0c320e4c29f85110a3a363c9458041036a49640a880b480ef449c02a830b1c5a0b6403b807b27ca15c203dc51900ed010600182871ce20104b5991771e1e12dc78b4077a24e00fc02a801b06524384213842b24d6104406980c106fe1a148cd807b094e4d8c03b407b8f32185a03bc1c900820054a3e804721ca52b4920810680ab38b416c8077084e10ac06886770cd2015203bce2d05b201ec2af8555064a01dc21480d3002d01ee01f91270652006c03d8075018e109434b8db3028226f47bb80411dce) (q (ReplayFast.packedGroup 6 0x1bc31f8053008e0224005c419013244440568ae3079a002c5704053808e10640128ad3189a162404c9111079a014a054c02700c900be3cc800126d201848d482d911d222ec47b8ae101922fdc62e96cd1af10076017863f000202a400e94790b3e00840ae89d503da077c06f80c38d96030a06fd1a911d222ec4c58648818701bc31f86c30d9a1b04a7486bb18961b9ca2840a9800246a447488bb018602a45a68b3b01c65b34a0e94db19762e42054c0c302060b648d488e7216223a403780a301522d2c5a992df1cbe03240d085cf1f3e2d42054d1a911de205c0548001235223a459c8c03018e13d459f40c3820646a4479885d11d201bc05180e70186064c18a80010b962cfc5f784f5018d030e08180e7000201bc05180c31e3a172c27a8c4d018f0d8406340c380de039c00091a911d2028c3a088b70d961b1436191a911e6217406f80c318ad037e06f8c4d1896145428080e5189d037e36180de81cf0b6400091a911d201bc3a08ae10b96038c62380c928fe317479c85150a022b8c072d1712221038e05181ca81bf46a4479885d018751448e186e7055e52aa017c06f014618fc0128c6315a600bc96f406f80de0094061804701be038c5aa85cd01ae31fa071c06f018604d402340df808e17142e3813501ae2d42061c63f00de00ac06180df001200ea06fc0c300de18fc1d585928187028c809406f9ce601bc08182e12872188400491a911d222ec31f815d03da164c321406f818601bc06bd479000101be28981030c7e05740f68f830ec646a447488bb000201bc20b89c4818746a447488bb0d6605740f680c30d9a4ddc06b8ae1062a3ca406dc68b0001035e0ae81ed235223a445d864926ee028c3a083d7116e004c3458f28818746a447480a30c7e588c78e80c3203a2a8a061c61b2a6d028e3b480a30162596ca7e40a38ed2593c061878103da000444e80a281ab0b6458780c918fd030e4278103001a030c61940cd91ee000200ec0010b3e51e4072801d2802080c0ae40cb8a020002063d2db28ce0684afc40c58d962f4a061c2f500cb0194015409798ea145467140958b1217f2046c103001e3342040cc8d15c25d5c9db407b81fe364a039c5130f3a006caf982a90b3e535403985df036e0492039c037017e0312033c14b047e1bac1a6947119e60dc2028c1f527f501362938463002500060138000808b1e043b4865b235223cc42e88f1116a239c44d80470bf612d40c58045071e01fc02b805b129e154c4a940458ba22b8a01fc7390c25000601e82f90402020436a862d19ba006c3b480010b8219547ca8685137a00fc022870521a60cb40e28e8d009a0e92022c01b00260cb40288edc807f195448286e30226108416d80e9266d000604a8045007e020401e8cdd003618fc3b4801302821a144de85c10e9246a403d800111e6217404680730892019a046c769007a050466e801b1d8601140408685235223cc42e803f0b8200044de8047002601ec3a480950c7e404c03980670d9e0232022c045012b00f404082f90ed2050434282cb04ad011600d8749002600f466e8ae10b1600fc040876902821a144de94db0b82025400080451a7a2fda022c58b235223c445a88e7106e23bc46488e9112e23ac3a083d30a5a1cac39780c3008a2f34633809718c5030e8d488f1116a239c41b88ef11922cec5c78b8b012f083427c8e4b0c9d02566648c351d860e72046cc3916ca30546744073807a337400d8769002605044de93c7282201eca9b80730d9e2f245ea8587166901ce5f08b3d0b0e304201fc769166d00f6008807300550046008801b00c205e401f808d018601d4a00817126ae1d242bc876d11ce42c406380950342595401e40958db24e040ba91bd012e3be415d8094818f006c0308011007e05e403a87490eda23cc42e80c326ae15e40b8808d197e519c1a88fb10a4a470c2e781a124a6074a061c061032e01d201fc01b007e01d60078ac0807f006c3b480cd002100f6a2f86e71f7642fc2e789eb0db24c84569954f1a96168c0fd8074805b037c016401180221da400d801320e61dc447390b100c22b04573945f001e0d5c1a886e71556051c05840118036004c83987690ee223cc42e88e7106e42c419680610d322b04aa68ae7225e45149be838b0032130c1458f3501be1b4c990803f0b5e0044378403586c20d44854833b0e5a0b5c16a813d0fd645b44558035007a1bc405bc05b0cc902d6013813281670f5c00940a983de27d2051c68b00dd027e3a487672bde4d0a04ad05d0d71010e1a980c2807705742c981fb23ee0b6401d92ff264a0d748f886e702a639a201dd1a911d222ec0ae81ed29661b2c584400f85ea018436980950086057400781031aea00ec990808480774bfc11f9613007651ea04ac2f50206003cabb8d1b05a20bd4030874f17fa3f5cb5e8d9b0c5e08b44da876c8087003c17a810300c2010c1048d9a8087003c17a810317fa5af40048d1a801f003c1b182f5020601843a7876d23e2519c47488e711e61b9c41b885d00860e2c7a6957706b235ac5e040439086010c5a182b516ae2f04317822d0d6242ac5bd40438516130c1b1869929b205fc06f86f1007f2364455803f0086016417e400f86c60bd403087690cb2003c04a82af0da61e648f886e71e0e1c7204ac2f5001e0d8c081874f0eda) (ReplayFast.packedGroup 6 0x2f0a018c0050b962aac1ad8077202500a60028b2d0a9a46a447788c9004600640028029007201340088cff1e6e00c2026c00517720024a94818f20260d640348d92807300140118029177246a4474874115a60d54b858ddf00720004002948f1b265144374803080730014008806119fe13dc3ee402596d63cdc5f940238046033401193210d861acc2a691a911e621744748039000a1d0401281a1037a398c04088b70b924de496f8d74804b008c35993210d86153402691a911d200e40028741291e398c45b80cb14c2173c002937928ce0094a839756809b00e40118061017206f437f403980461534ad240358cce18c2011c0650dbe008c9898060804701940e3802280631a2c708402380020194011805f0062008c0328005003218c456a80612352239c85880390dbe001401a80291b3900d68d488e90e820d4445b91a911e6217447390b111de2324474884305ea055c3a4945119da397c8e184c30be63cd40d582af056609ec1168df9006900e6002877f00a500c6011806515a646a4479885d007200c4aef80468073001404e87af23c20abc6934031800a1d24318818f1d96364a011c065000a01fca4780231c262b4c6c983510a4a51440c780830dd254dc7088c49008d008e032802302e20f84a3c81492211008e03286df03ea01fc0448083291e50340fd937b05b200143b4802300620cd42dc83bd27321d942d48ce509ae26b478b403183ea4b0c018921e8047019436f87890e2a011c03286df03ea01fc0448083291e50340fd937b05b21da473c906b0072008cb2385b90b9e01c40d08093009a034c67280050ed22b9c921808a809b50349058d8d09a616a402640938592430a044d23d0b323642041c0050af206248968ce280ff44ac030406580ca01843cd930900ca0184ad280010ed2001400c807f008e338c8098771058a23bc464868b000a1da4041835303065af46534083997e3cdc6ac407fabae3aca032c0012b4a00148d488e911ce210c46790b100fe020ca4794791cc606e40328e13193e2b4c0868d92810701fc8d488e92b4a00143a080472b0e22da03fc00500ed01be63b8c9e80cf356c3648c5280cb00143a094e9116e014e2e29437037e35d201dc691000100ae2e78e4c804b0d440634005800a005e0508000800b001400b884f1b9a00aa00bd1a911ce42c447488bb11d600143a0948f02c607b4a59802500a62b8400b86cb0a9a011c3d48e4306b2027c5d8401780a6001400b854d161d005ea47805315c2005c0128b9f06b21d248d488f310ba18fc94d93c3007634c2029c025000210c40b1800503ea07ec16c91a911d222ec0f694b3002e0314029806500fe019c4bd80ed00dd019e0008431235223a400b863f173a00ec033407f974e28c401f406f94e2019e479885d007e4a6c4ec4065802e523c0b191a911d222ec0f680c515bd014e0b191a911d222ec0f680c5000a153400b8b02807f0d64479885d11e222d42c481a91f0e34741c6838f096a062c03f4025a35223a445d816303da009406294b3002e2c24a47816303da00140fd81f5004a46a447488bb018a005c2a6803f0083239c85885a30b9e397c053940700cd00be16c802e807f055c16c8d7313f2045c571802f8eca00fc0e8837c804b46a447488bb02c607b4a59948f000a2b84012878106a200bc0498d46805f00148d488e91176058c0f693770c86188416c89df03ea07ec47390b1013e1a8c6a24025a352005c002854d161e23a45258afe802f00143728001002e13dc9b04023804600dc1e083c9009a34842d4401788ea0b648d488e91176005c8d894b2802f0024002854d000a0004a3c8475002e00bc02082d900a600941784053800211d400b802f000a46a4474804100a651e4028809b007213dc023808305b21fc437285212a92129468f90e508de04ac03285bb027205a45bf92df172101962da8a750bd1014e00b8005000251e423a802f008201443728c43004a1b9427b84ac804b00140fd81ed000246a4474889711760f3401286450c920624395877f0a5a2c52020c2190a9a050c193818c806302740ba8d0b139245ac1fa402f800a46a447488bb0dca337c0f694b312d1005e00084f72222001405d8016804b03cc7f0401780020f7c1f780050d6611d400484772a920094a068335036242bc9bd960f263a2d9c0b692d7224a1ccc06980170649009611e8804803b46a447390b123e232bc89d400581c201bc051863f000a00748d485eb11e223cc01288b510ba00040428431005e2d2c4d18c471796312c0d4874928f20e3c1c68c4d05120ae41b385891a3a010448f402f800a00742f5863f004a028c3b4802f169a00c496f402f800a00742f591a911e62174012929b153d00160448053000a4d4c0518741005e011c45b86c5155d00be359806505b20004044805300de00149a980a30c7e1d04a7488b7008e140401780c718960324626408980a601bc8d488f310ba4d4c41280a3004a022401783150132471406c94248133000428080c72b010226359802480a7035c0a2800526a622ec31f94e901125a0c0294089819a0092029d0692aad001640d805300ca4d4c45d80a305b2022417883c7000a1ccc06183b68113009406a8a4b1545014e037881b004a1b4c8d488e721624d4c44b80a909ee51e4029808918c651446578e5e8113))) (q (ReplayFast.packedGroup 6 0x5d4c85f840b0b9e00bc28c856c801b1d4447188392c79000e311805100720d8c37686ef0ea2142c397802d041a58f417f8e83107a20ec2e7817f1192215cba9838b0816016c1da8547000615b4436800d006900b639783630ea200b4180883d00be232402c80b6805b005428580510072015c08f802d0b9e15c401a402da26e520c0bd802c80bf1ec441d891310ae1e441c6808f07150096182802480a3014401240378056006a019c02b018200dc0118429017a00cc012803500a204bca43400f80a602cc02f4007801e001a000c1150001018600791d880bf003c7eb405d801e330202ac00f0429014e00785e080a31dd4000404d8f260002025c00f15c101260078ade808b003c5734043801e2baa020c00f15d100fe0078ab4807b00043c9868f19e21b343658c3b0a06339a01dc00f0056085201cc0010ef2009201ac0b5004900c600896110a6900be0128015016900aeacb8000805300043478c1a804b0004acb80010d2a006c012801f1db5006e00d801d06f5009600080490002565c10a80250001009e7758eed00163bc2012c6950039008e3448000803f4644000945d004e006c00e837b016a012c1e5806b00da49a48d5875d003e02fc05e815505e21cf405296ad042a3d4c48e8a66803b000400e87792cf1007616d801b004e066c00082db2cf202d43ba805d0d1214647af40178d1e000200ac6950001004e168820d00560bfa008d1310001003e0248000801b10c420a400b886a004a004c4130025001e3a28d07194e366c6f3835706c63182002c3d50025000600a800119ba00743b4964f01b6001400485eb002e338c3b8800d0016001c350800102ae004400c81fb03ea010468d8d9b022e5af4571802f19a1002e0028b108013003c0048005001600943cd8d92801f000406d800529e60462005c0010a9a239c85880110002003400380db003200147088ad31f4e0d8472f8cff23e2173c16c86e705363eec2d14009800202bc0084001801600ec000800d00220064002800f197e0024479885d18ee503c668400f8016000401d803d001a001c06d8011000a1da40078a591ab21b4c990835306d63844a018b1d2bae38740239537228a1b3c3738de716fa02aa007c00b007600340088019000a53ccb5e88f310ba1b4c22493131a35002e01d8001001a036c00c80051b8a329a000c00701ba00340538017000a001c00886d32642338c023800f000213dca0791a911e6217400680190016327c63b8d92801f0014a47800d1cc600443698017235223a43a09321008e164c45b400d8ed2001c792800f000e0044006801da81e0042007c0070022003c00e814b0dea058a00ec2e1275a001a007ccf50dd5002606d800529e6341a003c0110da64c4c00e854d001e057400e81f500120b6414d8011000e3d440764007800a003c00e8cdd2a5205740fa800905b20a6c8d488f1116a000400894ad000e025c03d85fd0b9e50349bd80230eca0df409680f480470014a948005266a2c6a003c769000e3aca00ec025001e46a4479885d0032001400e803b0046021453b8c81174630546ba401d80120c9c8938008801f1acc00091a911e621740088019000a003c348801d193e5524a5691c51b250076002800128f21a44588801d000a0004a3c8691008e12048d488f1116a10c4aa49455295a404c04a802b0089003e0048011000a0004a3c8cdd19c6011c89594ad001e2934279807a801f46a447888b5000a007499a835d238202ec0ca40098076001403a8009002225dc00782db05360144076400f801e00640028ad5000a5af4560400f800a036c59540098052036c00280091a0e55240074009800a00940148019001233fcb5e8172801300148d48001005251e424084310012274c5b58cf1007e5524046400980520064b5e8769001202c2014c593000a00948d488e92a52404cad38aab000a1d04b798a78804b206c0084023800a0242008c03b0022009401480230062579c0ae403181ae0042012c001002200a4011947902ba3704294818900520044a3c802302ba1f9401285cf2d363e14a93874713aa1dac97e88e706ba1eca012c02900460044a3c815d1b821f94a748189004a00143a08031235223ac7c29527261a275423f80c101a243540aa92fd061a1ea4772859f2a5100c6008930d00c201f40148023002251e40ae8dc10fca53a4012800508fe03440aa8073067d00960088029004600143b4959528aa47dc00091a928f2523c473815d006a42c47ee80730552569c4ea92fd06ba44eca0185cf261a531401281b306b62ed2012c5950ae900460118025003200a40088031008e001401c8bc316ae010c8d48b7b11d2239c16d88cf21624e2406d8bc08073011c0028741009a46a44748039116d01360238005202656541ad82db195230fc03c80db194d009601480110046528400291a9006223cc42e94e90032002403380252a92529a012c005004900c628a8000802300a40118019000a004401880391bb200c40c49537000a36f400084f5009a172caa4800900aa031c6a1404d800213d4002954900122e340638b7a8063011c0028189006254dc01cd48f28a900c6a5094e9235223cc42e80052a92529c0048067004b4a6c0374011804600a400c800500c20044ac98dff202655246de4011800a00440c495510ed623bc4648031004a) (q (ReplayFast.packedGroup 4 0x2c4a008c00919e1003e0048be2801b000c106836328be1e94486872d118d001e311884c8003000c011800b0dba1b7c0008c2d000e00246fe40018016008c00180150dbe1b7400e801b003e003400083ff00ba2da4775400d806a0074008805d008e006402080871559002e0268788801300440174003802a1b9c32c86e9000600ac0048017007200c455d8039034e2b0400d801d26ce00c40598ac500aa1b4c0938eeb07723d5a004c015001207b401c80351dfa0bc2004c009002a00ac32c8e6700a200e400f8035003a006c00894fb002e544c031800f004d002601580030dd2005400f80510072005c32c8ea9001a3a9c853821d043e0094004800b0042079401980cf1d4a49dc0ad801119f5003674e865d1d4d000e3748003002a005c01a801d00320bd402a80110096011402180a701663c0c36580130091000e00180190892083415a8857102a08a2001c00306a2005400e80a68007005c37386e90006006400a801d014e005400e8035041a00e41b1865905a2279417f88390b9e210c7e9822d001a32a408986d328961aea006c04d26c9000e00c8003041a0d8c01682fd005e1d0c311800d05a608341b186ed0dde1d4429f80570cca232c42e838b009e0e3202bc11f00a200e42059486805b083402880390ea220f43d888c91226) (ReplayFast.packedGroup 3 0x2a000400e802b002e008c0028019008a01040538003007d001600e803a8003008c00086dd0015000e00180068003007401580010026005c0028029001e00b401086230eb2000c207918b00c1001600e802b004e1d44001878f001a242c008801b001222ec00294a88027000400e802b00aa005c0128037003e006400980b31dd5004e006802b15810006009802b003a01743a2801716562b0c58380010eaa1b2c2e480a706a2241a004c009007900a60048028805b002446940278012014a012c00907fd00860048c0e8037002467340138012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38693 : (runProg 6 (evenMask 217) (s38693,get4 s38693 0) p38693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h63 h64 h74 h76 h84 h90 h94 h109 h110 h116 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,Z7411,(R u1 Z3 1)⟩,⟨(R u90 Z910 90),Z4435,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1760,(R Z5125 u84 84),Z1760,Z1760⟩,⟨(R Z2480 u64 64),Z5777,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3670,(R Z7765 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1924,Z5262,Z1924,Z1924⟩,⟨Z2657,(R Z6773 u4 4),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z4850 u12 12) u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u120 Z2073 120),Z5489,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6863 u4 4),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z716 7),Z4096,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),Z4977,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2247,Z5611,Z2247,Z2247⟩,⟨(R u62 Z3192 62),Z7016,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3525,Z7503,(R u65 Z22 65)⟩,⟨Z969,Z4506,Z969,Z969⟩,⟨Z1802,(R Z5160 u84 84),Z1802,Z1802⟩,⟨Z2507,(R (R Z5957 u4 4) u74 74),Z2507,Z2507⟩⟩,⟨⟨Z295,Z3727,Z7831,Z295⟩,⟨(R u71 Z1167 71),(R (R Z4772 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1966,Z5293,Z1966,Z1966⟩,⟨(R Z2740 u61 61),(R Z6795 u4 4),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z3973 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,(R (R Z4874 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5519,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2935 57),(R Z6887 u74 74),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z758,Z4195,Z758,Z758⟩,⟨Z1652,Z5005,Z1652,Z1652⟩,⟨Z2280,Z5645,Z2280,Z2280⟩,⟨Z3318,(R Z7073 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z7593 u28 28),(R u1 Z42 1)⟩,⟨Z1060,Z4582,Z1060,Z1060⟩,⟨Z1846,Z5217,Z1846,Z1846⟩,⟨(R Z2581 u52 52),(R Z6727 u4 4),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3782,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R (R Z4807 u12 12) u76 76),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u7 Z1996 7),Z5426,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2771 u125 125),(R Z6818 u4 4),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z626,(R (R Z3998 u12 12) u76 76),Z626,Z626⟩,⟨Z1484,(R Z4914 u84 84),Z1484,Z1484⟩,⟨Z2194,Z5544,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6921,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z805 u76 76),Z4247,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),Z5042,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5687,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3382,Z7222,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,(R Z7693 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1097,Z4694,Z1097,Z1097⟩,⟨(R u116 Z1864 116),Z5238,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2634 u52 52),(R Z6749 u4 4),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3833,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),(R (R Z4828 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,Z5448,Z2052,Z2052⟩,⟨(R u126 Z2815 126),(R (R Z6842 u4 4) u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z663,(R (R Z4031 u12 12) u76 76),Z663,Z663⟩,⟨(R u63 Z1557 63),Z4953,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2226,Z5582,Z2226,Z2226⟩,⟨(R u121 Z3058 121),Z6959,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4387,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z5091 u84 84),Z1740,Z1740⟩,⟨Z2432,Z5733,Z2432,Z2432⟩,⟨Z3430,Z7309,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z7422,(R u1 Z9 1)⟩,⟨Z922,Z4455,Z922,Z922⟩,⟨Z1764,(R Z5132 u84 84),Z1764,Z1764⟩,⟨Z2488,Z5803,Z2488,Z2488⟩⟩,⟨⟨Z269,Z3677,Z7772,Z269⟩,⟨(R u7 Z1137 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z5268,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6781 u4 4),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z4855 u12 12) u76 76),Z1372,Z1372⟩,⟨Z2078,Z5497,Z2078,Z2078⟩,⟨(R u120 Z2912 120),(R Z6868 u4 4),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4135 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z4982,Z1614,Z1614⟩,⟨Z2254,Z5618,Z2254,Z2254⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),Z7033,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,(R Z7522 u28 28),(R u65 Z26 65)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z4526,(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z1814,(R Z5174 u84 84),Z1814,Z1814⟩,⟨(R u57 Z2518 57),Z6577,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3754,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R (R Z4777 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1974 u110 110),Z5299,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2745 u61 61),(R Z6802 u4 4),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z519,(R (R (R Z3978 u12 12) u76 76) u84 84),Z519,Z519⟩,⟨(R u90 Z1424 90),(R (R Z4887 u12 12) u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2147,Z5525,Z2147,Z2147⟩,⟨(R u57 Z2941 57),(R (R Z6891 u28 28) u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z774,Z4206,Z774,Z774⟩,⟨(R Z1656 u94 94),Z5010,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2291 u76 76),Z5656,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3323,(R Z7078 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7634,(R u65 Z62 65)⟩,⟨Z1070,Z4649,Z1070,Z1070⟩,⟨(R u116 Z1850 116),Z5223,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2586 u52 52),(R (R Z6734 u4 4) u74 74),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3789,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),(R (R Z4813 u12 12) u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2012 71),Z5432,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2781 62),(R Z6828 u4 4),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4003 u12 12) u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1495 u94 94) u125 125),Z4922,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2204,Z5549,Z2204,Z2204⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6925,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z809 u76 76),Z4322,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5058 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2365 62),Z5696,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z7239,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3642,Z7727,(R Z190 u84 84)⟩,⟨Z1102,(R (R Z4736 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1894,Z5243,Z1894,Z1894⟩,⟨(R u116 Z2642 116),(R (R Z6754 u4 4) u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3859,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R Z4833 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u56 56),Z5457,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u63 Z2836 63),(R (R Z6847 u4 4) u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z676,(R (R Z4036 u12 12) u76 76),Z676,Z676⟩,⟨Z1564,Z4959,Z1564,Z1564⟩,⟨Z2234,Z5591,Z2234,Z2234⟩,⟨Z3071,Z6973,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z856 65),Z4399,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,(R Z5102 u84 84),Z1746,Z1746⟩,⟨(R Z2452 u127 127),Z5739,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3446,Z7329,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,Z7455,(R u1 Z14 1)⟩,⟨Z940,Z4475,Z940,Z940⟩,⟨Z1771,(R Z5141 u84 84),Z1771,Z1771⟩,⟨Z2498,Z5838,Z2498,Z2498⟩⟩,⟨⟨Z287,Z3694,Z7787,Z287⟩,⟨(R u7 Z1145 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1949,Z5273,Z1949,Z1949⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6786 u4 4),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R (R Z4862 u12 12) u76 76),Z1377,Z1377⟩,⟨(R u121 Z2112 121),Z5509,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6875 u4 4),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4151 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z4987,Z1637,Z1637⟩,⟨(R Z2268 u12 12),Z5623,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7059 u74 74),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R Z7568 u28 28),(R u65 Z30 65)⟩,⟨Z1044,Z4537,Z1044,Z1044⟩,⟨Z1818,(R Z5188 u84 84),Z1818,Z1818⟩,⟨(R u121 Z2542 121),(R Z6718 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3759,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,(R (R Z4782 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u7 Z1981 7),Z5308,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2757,(R Z6809 u4 4),Z2757,Z2757⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z3983 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1455,(R (R Z4896 u12 12) u76 76),Z1455,Z1455⟩,⟨Z2162,Z5532,Z2162,Z2162⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6895 u74 74),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z782,Z4215,Z782,Z782⟩,⟨(R u1 Z1666 1),Z5017,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2332 109),Z5665,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3339,(R Z7106 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7659,(R u65 Z68 65)⟩,⟨Z1075,Z4658,Z1075,Z1075⟩,⟨(R u116 Z1854 116),Z5228,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2598 116),(R (R Z6740 u4 4) u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3805,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R (R Z4817 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),Z5437,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2795 u56 56),(R Z6833 u4 4),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4010 u12 12) u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u62 Z1504 62),Z4926,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2212,Z5566,Z2212,Z2212⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6936 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z817 1),Z4343,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,(R Z5062 u84 84),Z1720,Z1720⟩,⟨(R u63 Z2407 63),Z5708,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3415,Z7295,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z194,Z3649,(R Z7737 u28 28),Z194⟩,⟨Z1109,(R (R Z4740 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1900,Z5249,Z1900,Z1900⟩,⟨(R u116 Z2646 116),(R Z6760 u4 4),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3863,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z4839 u12 12) u76 76),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2061,Z5467,Z2061,Z2061⟩,⟨(R Z2848 u56 56),(R Z6852 u4 4),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4055,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1581,Z4967,Z1581,Z1581⟩,⟨Z2238,Z5599,Z2238,Z2238⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6983,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z885 u26 26),Z4408,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1752,(R Z5108 u84 84),Z1752,Z1752⟩,⟨Z2459,Z5754,Z2459,Z2459⟩,⟨Z3452,Z7339,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7470,(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z4486,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1790,(R Z5150 u84 84),Z1790,Z1790⟩,⟨(R Z2502 u110 110),Z5848,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z291,Z3713,Z7814,Z291⟩,⟨(R u71 Z1158 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,Z5280,Z1956,Z1956⟩,⟨Z2719,(R Z6790 u4 4),Z2719,Z2719⟩⟩,⟨⟨(R Z462 u12 12),Z3915,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1386,(R (R Z4869 u12 12) u76 76),Z1386,Z1386⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5514,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6882 u4 4),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4167 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1642,Z4995,Z1642,Z1642⟩,⟨Z2273,Z5636,Z2273,Z2273⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7064 u74 74),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R Z7589 u28 28),(R u65 Z34 65)⟩,⟨Z1053,Z4562,Z1053,Z1053⟩,⟨Z1829,Z5211,Z1829,Z1829⟩,⟨(R u121 Z2550 121),(R Z6723 u4 4),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3775,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1199,(R (R Z4802 u12 12) u76 76),Z1199,Z1199⟩,⟨(R u7 Z1990 7),Z5421,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2766 u125 125),(R Z6813 u4 4),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z599,(R (R Z3994 u12 12) u76 76),Z599,Z599⟩,⟨(R Z1470 u61 61),(R Z4907 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5537,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2961 121),(R Z6900 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z798,Z4231,Z798,Z798⟩,⟨(R u65 Z1689 65),Z5036,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z5670,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3375,Z7176,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3617,Z7674,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z4676,Z1079,Z1079⟩,⟨(R u116 Z1860 116),Z5233,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2613,(R (R Z6744 u4 4) u74 74),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3823,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4822 u12 12) u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2030,Z5443,Z2030,Z2030⟩,⟨(R u126 Z2807 126),(R Z6838 u4 4),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z653,(R (R Z4023 u12 12) u76 76),Z653,Z653⟩,⟨(R u62 Z1516 62),Z4932,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2221,Z5572,Z2221,Z2221⟩,⟨(R u57 Z3033 57),Z6941,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4377,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5071 u84 84),Z1729,Z1729⟩,⟨(R Z2423 u45 45),Z5713,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3424,Z7300,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3661,(R Z7751 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z4745 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u109 Z1908 109),Z5256,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2651,(R Z6766 u4 4),Z2651,Z2651⟩⟩,⟨⟨Z386,Z3873,Z386,Z386⟩,⟨Z1358,(R (R Z4844 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2069,Z5475,Z2069,Z2069⟩,⟨(R u120 Z2857 120),(R Z6858 u4 4),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z707 7),Z4079,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1600,Z4972,Z1600,Z1600⟩,⟨Z2242,Z5604,Z2242,Z2242⟩,⟨(R u116 Z3117 116),(R Z6996 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u90 Z899 90),Z4428,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1756,(R Z5117 u84 84),Z1756,Z1756⟩,⟨Z2472,Z5770,Z2472,Z2472⟩,⟨Z3469,Z7364,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7413 u28 28),(R u1 Z4 1)⟩,⟨(R Z913 u84 84),Z4442,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1761,(R Z5127 u84 84),Z1761,Z1761⟩,⟨Z2485,Z5779,Z2485,Z2485⟩⟩,⟨⟨Z247,Z3671,(R Z7767 u28 28),Z247⟩,⟨Z1129,(R (R (R Z4753 u12 12) u76 76) u84 84),Z1129,Z1129⟩,⟨Z1925,Z5263,Z1925,Z1925⟩,⟨Z2665,(R Z6778 u4 4),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z401 1),Z3878,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1366 u28 28),(R (R Z4852 u12 12) u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2074,Z5490,Z2074,Z2074⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6864 u4 4),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z719 7),Z4099,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u127 127),Z4979,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2248,Z5612,Z2248,Z2248⟩,⟨(R u62 Z3193 62),Z7017,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3527,Z7508,(R u65 Z23 65)⟩,⟨Z971,Z4516,Z971,Z971⟩,⟨Z1805,(R Z5163 u84 84),Z1805,Z1805⟩,⟨(R u57 Z2509 57),(R Z5969 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z296,Z3729,Z296,Z296⟩,⟨(R u71 Z1169 71),(R (R Z4773 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,Z5294,Z1969,Z1969⟩,⟨(R Z2741 u61 61),(R (R Z6796 u4 4) u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z3974 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,(R (R Z4883 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2136,Z5521,Z2136,Z2136⟩,⟨(R u57 Z2937 57),(R Z6888 u74 74),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z761,Z4197,Z761,Z761⟩,⟨(R Z1653 u94 94),Z5006,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2285,Z5648,Z2285,Z2285⟩,⟨Z3319,(R Z7074 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R Z7594 u28 28),(R u1 Z43 1)⟩,⟨Z1062,Z4594,Z1062,Z1062⟩,⟨(R u116 Z1847 116),Z5218,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2582 u52 52),(R (R Z6731 u4 4) u74 74),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3783,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),(R (R Z4808 u12 12) u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1997 7),Z5427,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2772,(R (R Z6819 u4 4) u28 28),Z2772,Z2772⟩⟩,⟨⟨Z628,(R (R Z3999 u12 12) u76 76),Z628,Z628⟩,⟨Z1485,(R Z4915 u84 84),Z1485,Z1485⟩,⟨Z2196,Z5545,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z806 u76 76),Z4315,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),Z5043,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2360 62),Z5688,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z7224,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,Z7698,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1098,Z4715,Z1098,Z1098⟩,⟨Z1866,Z5240,Z1866,Z1866⟩,⟨(R Z2635 u52 52),(R Z6750 u4 4),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3835,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R (R Z4829 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u56 56),Z5450,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z2816 126),(R (R Z6843 u4 4) u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z664,(R (R Z4033 u12 12) u76 76),Z664,Z664⟩,⟨(R u63 Z1560 63),Z4954,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2230,Z5587,Z2230,Z2230⟩,⟨(R u121 Z3059 121),(R Z6961 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4388,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,(R Z5092 u84 84),Z1741,Z1741⟩,⟨Z2434,Z5734,Z2434,Z2434⟩,⟨Z3441,Z7320,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,Z7425,(R u1 Z11 1)⟩,⟨Z924,Z4463,Z924,Z924⟩,⟨Z1765,(R Z5134 u84 84),Z1765,Z1765⟩,⟨Z2489,Z5805,Z2489,Z2489⟩⟩,⟨⟨Z270,Z3689,Z7775,Z270⟩,⟨(R u7 Z1139 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1942,Z5270,Z1942,Z1942⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6782 u4 4),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z4857 u12 12) u76 76),Z1373,Z1373⟩,⟨Z2083,Z5499,Z2083,Z2083⟩,⟨(R u120 Z2913 120),(R Z6869 u4 4),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4142 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z4984,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2256,Z5619,Z2256,Z2256⟩,⟨(R u63 Z3231 63),(R Z7048 u74 74),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,Z7535,(R u65 Z27 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z4527,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z1815,(R Z5176 u84 84),Z1815,Z1815⟩,⟨(R u121 Z2535 121),(R (R Z6713 u4 4) u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3756,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R Z4778 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1975 u110 110),Z5301,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2748,(R Z6806 u4 4),Z2748,Z2748⟩⟩,⟨⟨Z531,(R (R (R Z3979 u12 12) u76 76) u84 84),Z531,Z531⟩,⟨(R u90 Z1433 90),(R (R Z4889 u12 12) u76 76),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2151,Z5526,Z2151,Z2151⟩,⟨(R u57 Z2945 57),(R Z6892 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z778,Z4207,Z778,Z778⟩,⟨(R Z1658 u94 94),Z5014,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2292 u76 76),Z5658,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3326,(R (R Z7097 u28 28) u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,Z7639,(R u65 Z64 65)⟩,⟨Z1072,Z4650,Z1072,Z1072⟩,⟨Z1851,Z5224,Z1851,Z1851⟩,⟨(R u116 Z2589 116),(R (R Z6735 u4 4) u74 74),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3792,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R (R Z4814 u12 12) u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2013 71),Z5433,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2789 62),(R (R Z6829 u4 4) u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4004 u12 12) u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1496 u94 94) u125 125),Z4923,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2207,Z5553,Z2207,Z2207⟩,⟨(R u57 Z3020 57),Z6927,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z810 u76 76),Z4331,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1706,(R Z5059 u84 84),Z1706,Z1706⟩,⟨(R u62 Z2367 62),Z5698,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,(R Z7248 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3644,Z7729,(R (R Z191 u76 76) u84 84)⟩,⟨Z1103,(R (R Z4737 u12 12) u76 76),Z1103,Z1103⟩,⟨(R Z1895 u45 45),Z5245,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u116 Z2643 116),(R Z6756 u4 4),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3860,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1316 90),(R (R Z4834 u12 12) u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2057,Z5458,Z2057,Z2057⟩,⟨(R u63 Z2840 63),(R Z6848 u4 4),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z680,(R (R Z4042 u12 12) u76 76),Z680,Z680⟩,⟨(R u63 Z1566 63),Z4960,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2235,Z5594,Z2235,Z2235⟩,⟨(R (R Z3092 u52 52) u64 64),Z6975,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z859,Z4400,Z859,Z859⟩,⟨Z1749,(R Z5103 u84 84),Z1749,Z1749⟩,⟨Z2454,Z5741,Z2454,Z2454⟩,⟨Z3447,(R Z7333 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3509,Z7456,(R u1 Z15 1)⟩,⟨Z942,Z4477,Z942,Z942⟩,⟨Z1773,(R Z5142 u84 84),Z1773,Z1773⟩,⟨Z2499,Z5839,Z2499,Z2499⟩⟩,⟨⟨Z288,Z3696,Z7788,Z288⟩,⟨(R u7 Z1146 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1950,Z5275,Z1950,Z1950⟩,⟨(R u116 Z2706 116),(R Z6787 u4 4),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z436 u74 74),Z3886,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1379,(R (R Z4863 u12 12) u76 76),Z1379,Z1379⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5510,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u120 Z2920 120),(R Z6877 u4 4),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4161 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z4989,Z1638,Z1638⟩,⟨Z2269,Z5632,Z2269,Z2269⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7060 u74 74),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7578 u28 28),(R u65 Z31 65)⟩,⟨Z1046,Z4539,Z1046,Z1046⟩,⟨Z1819,Z5208,Z1819,Z1819⟩,⟨(R u121 Z2544 121),(R Z6719 u4 4),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3760,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1187,(R (R Z4799 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u7 Z1984 7),Z5418,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2758,(R Z6810 u4 4),Z2758,Z2758⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z3984 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1461,(R (R Z4899 u12 12) u76 76),Z1461,Z1461⟩,⟨Z2164,Z5533,Z2164,Z2164⟩,⟨(R u121 Z2955 121),(R Z6896 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z783 u12 12),Z4225,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1672 1),Z5019,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2334 109),Z5666,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3341,(R Z7139 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7663,(R u65 Z71 65)⟩,⟨Z1076,Z4659,Z1076,Z1076⟩,⟨Z1857,Z5229,Z1857,Z1857⟩,⟨(R u116 Z2599 116),(R (R Z6741 u4 4) u74 74),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3806,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),(R (R Z4819 u12 12) u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2021 71),Z5438,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6834 u4 4),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4013 u12 12) u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u62 Z1509 62),Z4927,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2213,Z5567,Z2213,Z2213⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6937,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z823 1),Z4345,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R Z5063 u84 84),Z1723,Z1723⟩,⟨(R u63 Z2409 63),Z5710,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3417,(R Z7297 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3651,(R Z7742 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,(R (R Z4741 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u109 Z1902 109),Z5251,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u116 Z2647 116),(R Z6761 u4 4),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3864,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z4840 u12 12) u76 76),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u120 Z2064 120),Z5468,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2852 120),(R Z6853 u4 4),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4056,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1582,Z4968,Z1582,Z1582⟩,⟨Z2239,Z5601,Z2239,Z2239⟩,⟨(R u116 Z3105 116),Z6988,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z887,Z4415,Z887,Z887⟩,⟨Z1753,(R Z5109 u84 84),Z1753,Z1753⟩,⟨Z2461,Z5759,Z2461,Z2461⟩,⟨Z3455,Z7340,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7483,(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4494,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1791,(R Z5151 u84 84),Z1791,Z1791⟩,⟨(R Z2503 u110 110),Z5853,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z292,Z3716,Z7824,Z292⟩,⟨(R u71 Z1161 71),(R (R Z4769 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z5281,Z1957,Z1957⟩,⟨Z2723,(R Z6792 u4 4),Z2723,Z2723⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3931,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1388,(R (R Z4870 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u121 Z2123 121),Z5515,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2924 120),(R Z6884 u74 74),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4175 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z4996,Z1649,Z1649⟩,⟨Z2274,Z5638,Z2274,Z2274⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7069 u74 74),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7590 u28 28),Z35⟩,⟨Z1054,Z4564,Z1054,Z1054⟩,⟨(R Z1839 u52 52),Z5212,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2551 121),(R Z6724 u4 4),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3776,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,(R (R Z4803 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u7 Z1992 7),Z5422,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2767 u125 125),(R Z6814 u4 4),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z620,(R (R Z3995 u12 12) u76 76),Z620,Z620⟩,⟨(R Z1471 u61 61),(R Z4908 u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z5538,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u121 Z2962 121),Z6905,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z799,Z4232,Z799,Z799⟩,⟨(R u65 Z1692 65),Z5037,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5673,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3376,Z7179,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3618,Z7681,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,Z4679,Z1080,Z1080⟩,⟨(R u116 Z1861 116),Z5235,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2629,(R (R Z6745 u4 4) u74 74),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z337 7),Z3824,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4824 u12 12) u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2035,Z5444,Z2035,Z2035⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6839 u4 4) u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z654,(R (R Z4026 u12 12) u76 76),Z654,Z654⟩,⟨(R u62 Z1520 62),Z4933,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2222,Z5573,Z2222,Z2222⟩,⟨(R u121 Z3046 121),Z6942,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4379,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5088 u84 84),Z1734,Z1734⟩,⟨(R u109 Z2428 109),Z5715,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3425,Z7302,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3663,(R Z7754 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z4746 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u109 Z1911 109),Z5258,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2652,(R Z6767 u4 4),Z2652,Z2652⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨Z1361,(R (R Z4845 u12 12) u76 76),Z1361,Z1361⟩,⟨(R u120 Z2070 120),Z5477,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2863,(R Z6859 u4 4),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z710 7),Z4080,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1601 u127 127),Z4973,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2243,Z5606,Z2243,Z2243⟩,⟨(R Z3120 u122 122),Z7003,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u90 Z907 90),Z4429,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1757,(R Z5120 u84 84),Z1757,Z1757⟩,⟨(R Z2475 u64 64),Z5772,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3470,Z7369,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,Z7416,(R u1 Z5 1)⟩,⟨Z917,Z4443,Z917,Z917⟩,⟨Z1762,(R Z5128 u84 84),Z1762,Z1762⟩,⟨Z2486,Z5784,Z2486,Z2486⟩⟩,⟨⟨Z267,Z3672,Z7769,Z267⟩,⟨(R u7 Z1132 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,Z5264,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6779 u4 4),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u1 Z402 1),Z3879,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,(R (R Z4853 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u120 Z2075 120),Z5492,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6865 u4 4),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z720 7),Z4107,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,Z4980,Z1606,Z1606⟩,⟨Z2250,Z5613,Z2250,Z2250⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7026,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3528,Z7513,(R u65 Z24 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4518,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1808,(R Z5172 u84 84),Z1808,Z1808⟩,⟨(R u57 Z2512 57),(R Z6029 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z297,Z3750,Z297,Z297⟩,⟨(R u71 Z1171 71),(R (R Z4774 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1971 u110 110),Z5296,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2743 u61 61),(R Z6798 u4 4),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z3975 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1393,(R (R Z4884 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2141,Z5522,Z2141,Z2141⟩,⟨(R u57 Z2939 57),(R Z6889 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z762,Z4199,Z762,Z762⟩,⟨(R Z1654 u94 94),Z5007,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2289,Z5653,Z2289,Z2289⟩,⟨Z3320,(R Z7075 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R Z7596 u28 28),(R u1 Z44 1)⟩,⟨Z1064,Z4607,Z1064,Z1064⟩,⟨Z1848,Z5220,Z1848,Z1848⟩,⟨(R Z2584 u52 52),(R (R Z6732 u4 4) u74 74),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3786,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),(R (R Z4809 u12 12) u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2007 71),Z5429,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2777 62),(R Z6822 u4 4),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4001 u12 12) u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1487,(R Z4916 u84 84),Z1487,Z1487⟩,⟨Z2198,Z5546,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6923,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z807 u76 76),Z4316,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1701 65),Z5047,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2362 62),Z5691,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,Z7232,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3635,Z7701,(R (R Z188 u76 76) u84 84)⟩,⟨Z1100,(R (R (R Z4733 u12 12) u76 76) u84 84),Z1100,Z1100⟩,⟨Z1871,Z5241,Z1871,Z1871⟩,⟨(R Z2637 u52 52),(R Z6751 u4 4),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),Z3854,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R (R Z4831 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2054 u56 56),Z5452,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z2818 126),(R (R Z6844 u4 4) u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z667,(R (R Z4034 u12 12) u76 76),Z667,Z667⟩,⟨(R u63 Z1562 63),Z4955,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2232,Z5588,Z2232,Z2232⟩,⟨(R u121 Z3060 121),Z6965,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z853 65),Z4394,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5095 u84 84),Z1743,Z1743⟩,⟨(R u109 Z2438 109),Z5736,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,Z7428,(R u1 Z12 1)⟩,⟨Z926,Z4471,Z926,Z926⟩,⟨Z1767,(R Z5136 u84 84),Z1767,Z1767⟩,⟨Z2490,Z5807,Z2490,Z2490⟩⟩,⟨⟨Z271,Z3690,Z7777,Z271⟩,⟨(R u7 Z1141 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1943,Z5271,Z1943,Z1943⟩,⟨(R u116 Z2700 116),(R (R Z6783 u4 4) u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R (R Z4859 u12 12) u76 76),Z1374,Z1374⟩,⟨(R u57 Z2086 57),Z5501,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2914 120),(R Z6870 u4 4),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4143 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1629 u28 28) u64 64),Z4985,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2259,Z5620,Z2259,Z2259⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7056 u74 74),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7561,(R u65 Z28 65)⟩,⟨Z1023,Z4531,Z1023,Z1023⟩,⟨Z1816,(R Z5178 u84 84),Z1816,Z1816⟩,⟨(R u121 Z2538 121),(R Z6714 u4 4),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3757,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,(R (R Z4779 u12 12) u76 76),Z1177,Z1177⟩,⟨(R Z1976 u110 110),Z5303,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2752,(R Z6807 u4 4),Z2752,Z2752⟩⟩,⟨⟨Z535,(R (R (R Z3980 u12 12) u76 76) u84 84),Z535,Z535⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4890 u12 12) u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2157,Z5528,Z2157,Z2157⟩,⟨(R u57 Z2946 57),(R Z6893 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z779 u12 12),Z4210,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1659,Z5015,Z1659,Z1659⟩,⟨(R Z2293 u76 76),Z5659,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3328,(R Z7102 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,Z7655,(R u65 Z65 65)⟩,⟨Z1073,Z4652,Z1073,Z1073⟩,⟨(R u116 Z1852 116),Z5225,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2590 116),(R (R Z6737 u4 4) u74 74),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3801,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R Z4815 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2016 71),Z5434,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),(R Z6831 u4 4),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z637,(R (R Z4006 u12 12) u76 76),Z637,Z637⟩,⟨(R (R Z1497 u94 94) u125 125),Z4924,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2209,Z5555,Z2209,Z2209⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z811,Z4335,Z811,Z811⟩,⟨Z1712,(R Z5060 u84 84),Z1712,Z1712⟩,⟨(R u62 Z2368 62),Z5700,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3412,Z7258,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3645,(R Z7733 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1105,(R (R Z4738 u12 12) u76 76),Z1105,Z1105⟩,⟨(R Z1897 u45 45),Z5247,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u116 Z2644 116),(R Z6757 u4 4),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3861,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z4836 u12 12) u76 76),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2058,Z5460,Z2058,Z2058⟩,⟨(R u63 Z2842 63),(R Z6849 u4 4),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4043 u12 12) u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1574,Z4961,Z1574,Z1574⟩,⟨Z2236,Z5596,Z2236,Z2236⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6976,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z864,Z4402,Z864,Z864⟩,⟨Z1750,(R Z5104 u84 84),Z1750,Z1750⟩,⟨Z2455,Z5743,Z2455,Z2455⟩,⟨Z3449,Z7334,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3510,Z7457,(R u1 Z16 1)⟩,⟨Z943,Z4478,Z943,Z943⟩,⟨Z1787,(R Z5143 u84 84),Z1787,Z1787⟩,⟨Z2500,Z5841,Z2500,Z2500⟩⟩,⟨⟨Z289,Z3707,Z7791,Z289⟩,⟨(R u7 Z1148 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1951,Z5278,Z1951,Z1951⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6788 u4 4),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z447,(R (R Z3895 u12 12) u76 76),Z447,Z447⟩,⟨Z1384,(R (R Z4864 u12 12) u76 76),Z1384,Z1384⟩,⟨(R u121 Z2117 121),Z5511,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6878 u4 4),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4162 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,Z4991,Z1639,Z1639⟩,⟨Z2270,Z5633,Z2270,Z2270⟩,⟨(R u126 Z3302 126),(R Z7061 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,Z7587,(R u65 Z32 65)⟩,⟨Z1049,Z4547,Z1049,Z1049⟩,⟨Z1820,Z5209,Z1820,Z1820⟩,⟨(R u121 Z2547 121),(R Z6720 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3762,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,(R (R Z4800 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u7 Z1986 7),Z5419,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2761,(R Z6811 u4 4),Z2761,Z2761⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z3990 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1464,(R Z4904 u84 84),Z1464,Z1464⟩,⟨(R (R Z2183 u110 110) u122 122),Z5535,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2956 121),(R Z6897 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z787,Z4226,Z787,Z787⟩,⟨(R u1 Z1674 1),Z5023,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u109 Z2336 109),Z5667,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3372,(R Z7158 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z7667,Z88⟩,⟨Z1077,Z4666,Z1077,Z1077⟩,⟨(R u116 Z1858 116),Z5230,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2602 116),(R (R Z6742 u4 4) u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3809,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1253 57),(R (R Z4820 u12 12) u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2022 71),Z5439,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2803 126),(R Z6835 u4 4),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z646,(R (R Z4014 u12 12) u76 76),Z646,Z646⟩,⟨(R u62 Z1510 62),Z4930,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2217,Z5568,Z2217,Z2217⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6938,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z825 1),Z4350,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,(R Z5066 u84 84),Z1724,Z1724⟩,⟨(R u63 Z2411 63),Z5711,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3420,Z7298,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3656,(R Z7743 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R (R Z4742 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1903,Z5252,Z1903,Z1903⟩,⟨(R u116 Z2648 116),(R Z6763 u4 4),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3866,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1341,(R (R Z4842 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2067,Z5471,Z2067,Z2067⟩,⟨(R u120 Z2854 120),(R Z6856 u4 4),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4064,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1590,Z4969,Z1590,Z1590⟩,⟨Z2240,Z5602,Z2240,Z2240⟩,⟨(R u116 Z3106 116),(R Z6993 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u90 Z895 90),Z4422,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1754,(R Z5111 u84 84),Z1754,Z1754⟩,⟨Z2463,Z5768,Z2463,Z2463⟩,⟨Z3456,Z7342,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,Z7485,(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z4498,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1796,(R Z5155 u84 84),Z1796,Z1796⟩,⟨(R Z2504 u110 110),Z5855,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z293,Z3722,Z7826,Z293⟩,⟨(R u71 Z1163 71),(R (R Z4770 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1960,Z5283,Z1960,Z1960⟩,⟨Z2729,(R Z6793 u4 4),Z2729,Z2729⟩⟩,⟨⟨(R Z465 u26 26),Z3939,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1389,(R (R Z4871 u12 12) u76 76),Z1389,Z1389⟩,⟨(R u121 Z2125 121),Z5516,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2928 120),(R Z6885 u74 74),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4183 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,Z4998,Z1650,Z1650⟩,⟨Z2276,Z5639,Z2276,Z2276⟩,⟨(R u126 Z3306 126),(R Z7070 u74 74),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,(R Z7591 u28 28),(R u1 Z40 1)⟩,⟨Z1056,Z4567,Z1056,Z1056⟩,⟨(R (R Z1844 u4 4) u52 52),Z5215,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2556,(R Z6725 u4 4),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z320 71),Z3778,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R (R Z4804 u12 12) u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1993 7),Z5424,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2769 u125 125),(R Z6815 u4 4),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z3996 u12 12) u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1472 u61 61),(R Z4910 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z5540,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z6918,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z800,Z4234,Z800,Z800⟩,⟨(R u65 Z1694 65),Z5038,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5674,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3378,Z7193,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,Z7684,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z4686,Z1082,Z1082⟩,⟨Z1862,Z5236,Z1862,Z1862⟩,⟨Z2632,(R (R Z6747 u4 4) u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3825,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4826 u12 12) u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2041,Z5445,Z2041,Z2041⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6840 u4 4) u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z656,(R (R Z4027 u12 12) u76 76),Z656,Z656⟩,⟨Z1553,Z4935,Z1553,Z1553⟩,⟨Z2223,Z5577,Z2223,Z2223⟩,⟨(R u121 Z3047 121),Z6950,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4383,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,(R Z5089 u84 84),Z1738,Z1738⟩,⟨(R u109 Z2429 109),Z5718,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3427,Z7303,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3665,(R Z7760 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z4747 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u109 Z1914 109),Z5259,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2655,(R (R Z6769 u4 4) u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),(R (R Z4847 u12 12) u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2071,Z5479,Z2071,Z2071⟩,⟨Z2864,(R Z6860 u4 4),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z713 7),Z4083,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1602 u127 127),Z4974,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2244,Z5608,Z2244,Z2244⟩,⟨(R u62 Z3189 62),Z7005,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u90 Z908 90),Z4431,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1758,(R Z5121 u84 84),Z1758,Z1758⟩,⟨(R Z2477 u64 64),Z5774,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,Z7380,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z7417,(R u1 Z6 1)⟩,⟨Z919,Z4450,Z919,Z919⟩,⟨Z1763,(R Z5131 u84 84),Z1763,Z1763⟩,⟨Z2487,Z5800,Z2487,Z2487⟩⟩,⟨⟨Z268,Z3675,Z7771,Z268⟩,⟨(R u7 Z1135 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,Z5266,Z1931,Z1931⟩,⟨(R u116 Z2695 116),(R Z6780 u4 4),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z404 1),Z3880,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1370,(R (R Z4854 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u120 Z2076 120),Z5494,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6866 u4 4),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z722 7),Z4115,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1609,Z4981,Z1609,Z1609⟩,⟨Z2253,Z5615,Z2253,Z2253⟩,⟨(R u126 Z3201 126),Z7031,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3530,Z7518,(R u65 Z25 65)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z4525,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z1813,(R Z5173 u84 84),Z1813,Z1813⟩,⟨(R u57 Z2515 57),(R Z6409 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z298,Z3752,Z298,Z298⟩,⟨(R u71 Z1172 71),(R (R Z4775 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1972 u110 110),Z5298,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2744 u61 61),(R Z6799 u4 4),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z3976 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 Z1421 90),(R (R Z4885 u12 12) u76 76),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2145,Z5523,Z2145,Z2145⟩,⟨(R u57 Z2940 57),(R Z6890 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z772,Z4203,Z772,Z772⟩,⟨(R Z1655 u94 94),Z5008,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2290 u76 76),Z5654,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3321,(R Z7077 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,Z7615,(R u1 Z45 1)⟩,⟨Z1067,Z4614,Z1067,Z1067⟩,⟨Z1849,Z5222,Z1849,Z1849⟩,⟨Z2585,(R (R Z6733 u4 4) u74 74),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z326 71),Z3787,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),(R (R Z4811 u12 12) u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2010 71),Z5431,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2780 62),(R Z6825 u4 4),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z631,(R (R Z4002 u12 12) u76 76),Z631,Z631⟩,⟨Z1490,(R Z4919 u84 84),Z1490,Z1490⟩,⟨Z2200,Z5547,Z2200,Z2200⟩,⟨Z3018,Z6924,Z3018,Z3018⟩⟩,⟨⟨Z808,Z4319,Z808,Z808⟩,⟨(R u65 Z1703 65),Z5052,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2364 62),Z5694,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,(R Z7238 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3641,Z7708,(R Z189 u76 76)⟩,⟨Z1101,(R (R Z4734 u12 12) u76 76),Z1101,Z1101⟩,⟨(R Z1893 u45 45),Z5242,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2640 116),(R Z6753 u4 4),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3858,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R Z4832 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u56 56),Z5454,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2825,(R (R Z6845 u4 4) u28 28),Z2825,Z2825⟩⟩,⟨⟨Z669,(R (R Z4035 u12 12) u76 76),Z669,Z669⟩,⟨(R u63 Z1563 63),Z4956,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2233,Z5589,Z2233,Z2233⟩,⟨(R Z3069 u127 127),(R Z6972 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z854 65),Z4396,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R Z5100 u84 84),Z1744,Z1744⟩,⟨(R u109 Z2440 109),Z5738,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3445,Z7323,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,(R Z7449 u28 28),(R u1 Z13 1)⟩,⟨Z938,Z4473,Z938,Z938⟩,⟨Z1770,(R Z5138 u84 84),Z1770,Z1770⟩,⟨Z2497,Z5809,Z2497,Z2497⟩⟩,⟨⟨Z286,Z3691,Z7778,Z286⟩,⟨(R u7 Z1143 7),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1945,Z5272,Z1945,Z1945⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6785 u4 4),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z4861 u12 12) u76 76),Z1375,Z1375⟩,⟨(R u57 Z2099 57),Z5504,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6874 u4 4),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4147 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z4986,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2264 u12 12),Z5621,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7058 u28 28) u74 74),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7563,(R u65 Z29 65)⟩,⟨Z1032,Z4534,Z1032,Z1032⟩,⟨Z1817,(R Z5181 u84 84),Z1817,Z1817⟩,⟨(R u121 Z2541 121),(R Z6716 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3758,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z4780 u12 12) u76 76),Z1182,Z1182⟩,⟨Z1977,Z5305,Z1977,Z1977⟩,⟨Z2755,(R (R Z6808 u4 4) u28 28),Z2755,Z2755⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z3982 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1447,(R (R Z4892 u12 12) u76 76),Z1447,Z1447⟩,⟨Z2159,Z5530,Z2159,Z2159⟩,⟨(R u57 Z2947 57),(R Z6894 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z780 u12 12),Z4211,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),Z5016,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2294 u76 76),Z5663,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3337,(R Z7104 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3611,Z7657,(R u65 Z67 65)⟩,⟨Z1074,Z4654,Z1074,Z1074⟩,⟨Z1853,Z5226,Z1853,Z1853⟩,⟨Z2596,(R (R (R Z6738 u4 4) u28 28) u74 74),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z330 71),Z3803,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R (R Z4816 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u71 Z2018 71),Z5436,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),(R Z6832 u4 4),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4009 u12 12) u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1498 u94 94) u125 125),Z4925,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2210,Z5557,Z2210,Z2210⟩,⟨(R u57 Z3022 57),Z6934,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4342,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,(R Z5061 u84 84),Z1715,Z1715⟩,⟨Z2401,Z5703,Z2401,Z2401⟩,⟨Z3413,Z7261,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3647,(R Z7734 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1108,(R (R Z4739 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u109 Z1899 109),Z5248,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u116 Z2645 116),(R Z6759 u4 4),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3862,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z4838 u12 12) u76 76),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u120 Z2059 120),Z5466,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u63 Z2843 63),(R Z6851 u4 4),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z4044 u12 12) u76 76),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1580,Z4966,Z1580,Z1580⟩,⟨Z2237,Z5598,Z2237,Z2237⟩,⟨(R (R Z3094 u28 28) u64 64),Z6978,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z877,Z4407,Z877,Z877⟩,⟨Z1751,(R Z5105 u84 84),Z1751,Z1751⟩,⟨Z2458,Z5748,Z2458,Z2458⟩,⟨Z3451,Z7338,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,Z7458,(R u1 Z17 1)⟩,⟨Z958,Z4485,Z958,Z958⟩,⟨Z1788,(R Z5148 u84 84),Z1788,Z1788⟩,⟨(R Z2501 u110 110),Z5845,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨Z290,Z3708,Z7812,Z290⟩,⟨(R u7 Z1149 7),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1954,Z5279,Z1954,Z1954⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6789 u4 4),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3898,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1385,(R (R Z4866 u12 12) u76 76),Z1385,Z1385⟩,⟨(R u121 Z2119 121),Z5512,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6880 u4 4),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4163 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,Z4992,Z1640,Z1640⟩,⟨Z2271,Z5634,Z2271,Z2271⟩,⟨(R u126 Z3303 126),(R Z7063 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R Z7588 u28 28),(R u65 Z33 65)⟩,⟨Z1051,Z4554,Z1051,Z1051⟩,⟨Z1823,Z5210,Z1823,Z1823⟩,⟨(R u121 Z2548 121),(R (R Z6721 u4 4) u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3763,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1196,(R (R Z4801 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u7 Z1987 7),Z5420,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2764,(R Z6812 u4 4),Z2764,Z2764⟩⟩,⟨⟨Z545,(R (R Z3991 u12 12) u76 76),Z545,Z545⟩,⟨(R Z1469 u61 61),(R Z4906 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z5536,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u121 Z2957 121),(R Z6898 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z794,Z4227,Z794,Z794⟩,⟨(R u1 Z1675 1),Z5024,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u109 Z2339 109),Z5668,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3373,Z7173,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3616,Z7673,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1078,Z4667,Z1078,Z1078⟩,⟨Z1859,Z5231,Z1859,Z1859⟩,⟨(R Z2611 u122 122),(R (R Z6743 u4 4) u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z334,Z3817,Z334,Z334⟩,⟨(R u57 Z1254 57),(R (R Z4821 u12 12) u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2023 71),Z5441,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2806 126),(R Z6836 u4 4),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z652,(R (R Z4022 u12 12) u76 76),Z652,Z652⟩,⟨(R u62 Z1515 62),Z4931,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2220,Z5570,Z2220,Z2220⟩,⟨(R u57 Z3032 57),Z6939,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z827 1),Z4371,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,(R Z5067 u84 84),Z1726,Z1726⟩,⟨(R u63 Z2420 63),Z5712,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3422,Z7299,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3658,(R Z7744 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R (R Z4744 u12 12) u76 76),Z1121,Z1121⟩,⟨(R u109 Z1905 109),Z5254,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u116 Z2649 116),(R Z6764 u4 4),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3868,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R (R Z4843 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u120 Z2068 120),Z5474,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2855 120),(R Z6857 u4 4),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,⟨Z1591,Z4970,Z1591,Z1591⟩,⟨Z2241,Z5603,Z2241,Z2241⟩,⟨Z3116,(R Z6995 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z897,Z4423,Z897,Z897⟩,⟨Z1755,(R Z5116 u84 84),Z1755,Z1755⟩,⟨Z2467,Z5769,Z2467,Z2467⟩,⟨Z3458,Z7363,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z7491 u28 28),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),Z4499,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1799,(R Z5158 u84 84),Z1799,Z1799⟩,⟨(R Z2506 u110 110),Z5858,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z294,Z3725,Z7829,Z294⟩,⟨(R u71 Z1165 71),(R (R Z4771 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,Z5292,Z1963,Z1963⟩,⟨Z2735,(R Z6794 u4 4),Z2735,Z2735⟩⟩,⟨⟨Z493,Z3947,Z493,Z493⟩,⟨Z1390,(R (R Z4872 u12 12) u76 76),Z1390,Z1390⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5517,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2933 57),(R Z6886 u74 74),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4193,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1651,Z5002,Z1651,Z1651⟩,⟨Z2279,Z5641,Z2279,Z2279⟩,⟨Z3317,(R (R Z7072 u28 28) u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z7592 u28 28),(R u1 Z41 1)⟩,⟨Z1058,Z4575,Z1058,Z1058⟩,⟨Z1845,Z5216,Z1845,Z1845⟩,⟨Z2560,(R Z6726 u4 4),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z321 71),Z3780,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R (R Z4806 u12 12) u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1995 7),Z5425,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2770 u125 125),(R Z6817 u4 4),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z3997 u12 12) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1473 u61 61),(R Z4911 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2189,Z5542,Z2189,Z2189⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6920,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z804,Z4239,Z804,Z804⟩,⟨(R u65 Z1695 65),Z5040,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z5678,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R Z7688 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z4687,Z1088,Z1088⟩,⟨(R u116 Z1863 116),Z5237,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2633,(R Z6748 u4 4),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4827 u12 12) u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2048,Z5447,Z2048,Z2048⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6841 u4 4) u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z657,(R (R Z4030 u12 12) u76 76),Z657,Z657⟩,⟨Z1554,Z4952,Z1554,Z1554⟩,⟨Z2224,Z5579,Z2224,Z2224⟩,⟨(R u121 Z3048 121),Z6955,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4384,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,(R Z5090 u84 84),Z1739,Z1739⟩,⟨(R u109 Z2431 109),Z5732,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3428,Z7308,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3668,(R Z7763 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z4749 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1920,Z5261,Z1920,Z1920⟩,⟨Z2656,(R Z6772 u4 4),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z4849 u12 12) u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u120 Z2072 120),Z5488,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2877 u127 127),(R Z6862 u4 4),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4084,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1603 u127 127),Z4975,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2245,Z5610,Z2245,Z2245⟩,⟨(R u62 Z3191 62),Z7012,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z909,Z4432,Z909,Z909⟩,⟨Z1759,(R Z5123 u84 84),Z1759,Z1759⟩,⟨(R Z2478 u64 64),Z5775,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3472,Z7396,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38693 ok38693)
