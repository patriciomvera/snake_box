import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s35714 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 7453277321781414592534) (lf 90117)) (node (lf 12013854883) (lf 1053952271081603083) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 864785691555921964) (lf 14564270217) (lf 14564270217)) (node (lf 15772442787) (lf 9150593986731289870426) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 3440987) (lf 104465954062378) (lf 1155085)) (node (lf 1062946280693907620) (lf 1117024658312331376) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353737) (lf 7896161326730020814902) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315742765) (lf 936833392740794394) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013756563) (lf 774704907143184412) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362191382) (lf 8412697168098940895260) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332287348809) (lf 1035933474257207360) (lf 53332287348809) (lf 53332287348809)) (node (lf 974931) (lf 7453151213295266594824) (lf 974931) (lf 974931))) (node (node (lf 120407194837147) (lf 1008900883859898412) (lf 120407194837147) (lf 120407194837147)) (node (lf 1614019) (lf 125357748158536) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 9150639012831959007304) (lf 6241755165) (lf 6241755165)) (node (lf 17249018081) (lf 6272586616372495335436) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3408183) (lf 7674611231267590848538) (lf 1204363)) (node (lf 10846928735012479320070) (lf 136348770959436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173196812426) (lf 1035922479140929580) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1892455) (lf 9150621013826612281444) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 3457381) (lf 936849889374634032) (lf 647185)) (node (lf 12819226795) (lf 774704901707366428) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 900825483422728250) (lf 6107586627) (lf 6107586627)) (node (lf 7584211047) (lf 138001058709546) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220741) (lf 1026906486276390940) (lf 1220741) (lf 1220741)) (node (lf 1515703) (lf 119858310889516) (lf 1515703) (lf 1515703)) (node (lf 136904298930391) (lf 8486484164185122619456) (lf 136904298930391) (lf 136904298930391)) (node (lf 1126035161941164210) (lf 7453250292487068925960) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10478164998020038557708) (lf 981884783653765174) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 55531042021381) (lf 123159530176596) (lf 55531042021381) (lf 55531042021381)) (node (lf 6376087583) (lf 1117012562409111628) (lf 6376087583) (lf 6376087583)) (node (lf 3449251) (lf 7969759128750899150860) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8191264180520473935898) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1026938372113596502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 8855446056262632734764) (lf 1695823) (lf 1695823)) (node (lf 8121000009) (lf 1130517864806744072) (lf 8121000009) (lf 8121000009))) (node (node (lf 1433759) (lf 3482023) (lf 114361961480272) (lf 1433759)) (node (lf 132504104607917) (lf 7379562406379015110684) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726246480931749908) (lf 119852807847994) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913600174) (lf 16845881528) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14429708439) (lf 14227767307) (lf 14429708439) (lf 14429708439)) (node (lf 1414162721943142426) (lf 126456051843126) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 51133398212635) (lf 981894675969966152) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130743) (lf 909831587460890632) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579287) (lf 119852807700491) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276696404100) (lf 128657491050586) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 53332690018385) (lf 8412679184486756958292) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 7674755338759085572108) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 882806693175001126) (lf 9740205138888510980100)) (node (lf 59926403964941) (lf 1053965465221333003) (lf 59926403964941) (lf 59926403964941)) (node (lf 1958095) (lf 8265006136212335362102) (lf 1958095) (lf 1958095)) (node (lf 131407546245347) (lf 1130494776001740822) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 11879456905) (lf 3375485) (lf 936859785918808138) (lf 11879456905)) (node (lf 12282388627) (lf 981870486714155036) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1053967664244621370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363537) (lf 1130525565817438282) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1777813) (lf 16643981323) (lf 1777813) (lf 1777813)) (node (lf 175926223011888) (lf 109964048269376) (lf 175926223011888) (lf 175926223011888)) (node (lf 120410684874907) (lf 8855401035659521736776) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056411) (lf 5682263784414951669772) (lf 2056411) (lf 2056411))) (node (node (lf 15101075613) (lf 981890277923356683) (lf 15101075613) (lf 15101075613)) (node (lf 1646665) (lf 136355146301546) (lf 1646665) (lf 1646665)) (node (lf 17248821457) (lf 8634058128869695373398) (lf 17248821457) (lf 17248821457)) (node (lf 3326231) (lf 936849887495585812) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286727) (lf 3244331) (lf 909831588400414742) (lf 286727)) (node (lf 1351717) (lf 117653516156939) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 8633941012189639344172) (lf 58829979623499) (lf 58829979623499)) (node (lf 6778806341) (lf 9150612001129799385178) (lf 6778806341) (lf 6778806341))) (node (node (lf 81000833945388945089052676) (lf 3162463) (lf 936853187506864170) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 9150539923744552026166) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7315693645) (lf 1130534358689366042) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243008891726479364) (lf 864776894657298443) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669463) (lf 8855446047466539712540) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769429) (lf 8043735284817523802176) (lf 66526963769429) (lf 66526963769429)) (node (lf 679987) (lf 7453160220494521352200) (lf 679987) (lf 679987))) (node (node (lf 8043492070650799079562) (lf 1053936877918584843) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1663171) (lf 136352864600136) (lf 1663171) (lf 1663171)) (node (lf 15101305045) (lf 1008922871206674508) (lf 15101305045) (lf 15101305045)) (node (lf 17248821441) (lf 7453178237092054122508) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3391803) (lf 7453277323980437848090) (lf 1597587)) (node (lf 100617059360931) (lf 1008922874092453972) (lf 100617059360931) (lf 100617059360931)) (node (lf 59928820162635) (lf 8265096202707324796972) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577847527) (lf 8855491124144743727206) (lf 16577847527) (lf 16577847527))) (node (node (lf 647179) (lf 3359083) (lf 1071961176730878000) (lf 647179)) (node (lf 16040583343) (lf 7822194192156302082076) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1026926274868150330) (lf 14295916691) (lf 14295916691)) (node (lf 7449927759) (lf 1130522265135022122) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295474325) (lf 1116978478823964700) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 128654404042796) (lf 16711622839) (lf 16711622839)) (node (lf 123709622493385) (lf 8634085138372831739968) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023543) (lf 855780695350837256) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 1026920779927552054) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 131955623329876) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195679) (lf 1080987063388209228) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178761) (lf 8781442889593360089100) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 828753601907441700) (lf 13221568645)) (node (lf 129204361715875) (lf 1117010364661170262) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989323) (lf 8855464070661142249516) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 1130484879725854732) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 3473779) (lf 936856486981271620) (lf 1187857)) (node (lf 1080969475564880044) (lf 8412580074508629049372) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510599237829) (lf 131948912148538) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584211053) (lf 122058139672670) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782210711) (lf 14630469643) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 12885426234) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955625001034) (lf 1117002666804346952) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1117028512710705334) (lf 7453367386077380771848) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14966579351) (lf 126453166161978) (lf 14966579351) (lf 14966579351)) (node (lf 14430101705) (lf 126458870415456) (lf 14430101705) (lf 14430101705)) (node (lf 1585320401457348688) (lf 8265123246295321624660) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293455) (lf 8781623033578455236620) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490004101) (lf 3424597) (lf 999900283486847014) (lf 13490004101)) (node (lf 90673421238059478307651620) (lf 1117015862219309152) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434569) (lf 7822320307239519846454) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407411962027) (lf 138001461198870) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027202705) (lf 3473789) (lf 972891881472720976) (lf 14027202705)) (node (lf 12349489316) (lf 1080949679992700956) (lf 12349489316) (lf 12349489316)) (node (lf 16577667287) (lf 1080992560946430010) (lf 16577667287) (lf 16577667287)) (node (lf 141303419117745) (lf 1130534362313244752) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1515657) (lf 94561892663307) (lf 1515657) (lf 1515657)) (node (lf 106115691389105) (lf 119859653066816) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224362949183415074970) (lf 8855419050058031251528) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105595) (lf 6493920523659648335884) (lf 2105595) (lf 2105595))) (node (node (lf 15101075601) (lf 1026926274868150283) (lf 15101075601) (lf 15101075601)) (node (lf 5973286981) (lf 7379517379178834346028) (lf 5973286981) (lf 5973286981)) (node (lf 7181475939) (lf 8634085150467459645526) (lf 7181475939) (lf 7181475939)) (node (lf 3277083) (lf 7674755343157132083220) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3391789) (lf 7674755344256643710998) (lf 286739)) (node (lf 125905692565667) (lf 123151745384459) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 8265042159511796252716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930162274341) (lf 9150666044325327929434) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 6346382602072256233604) (lf 3342687) (lf 7674755355251759988778) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 117658213859356) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906933904) (lf 9150548930943806783542) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 15906726117) (lf 1130500274633703462) (lf 15906726117) (lf 15906726117))) (node (node (lf 1220755) (lf 954848892238331932) (lf 1220755) (lf 1220755)) (node (lf 135802505322647) (lf 9150611967044938924060) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601495457864) (lf 8634031095177303195712) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2023635) (lf 7453223270889304653832) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 100059450884107) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 15033172044) (lf 15235375299) (lf 15235375299)) (node (lf 1826911) (lf 1080980466318344268) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 828753600296828940) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3522875) (lf 882806692369694746) (lf 872488965)) (node (lf 126455515504802) (lf 1053958868151468043) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388872717) (lf 8043744281021662281772) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584145509) (lf 16845881461) (lf 7584145509) (lf 7584145509))) (node (node (lf 81605370723245044590002182) (lf 3506539) (lf 7969903263730184568880) (lf 81605370723245044590002182)) (node (lf 11216124835161333678124) (lf 7379517370382741323804) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569923) (lf 954873077803057210) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090831) (lf 104465416757296) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47832447049751) (lf 12214951990) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711688377) (lf 105565330604086) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 8855464081656258527296) (lf 14564368585) (lf 14564368585)) (node (lf 8121147447) (lf 7969786148149640167432) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 105557411708939) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 125358687682646) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008928926708973774) (lf 1080989262411497548) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293449) (lf 936849886958714892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 909828290805055524) (lf 11074183301)) (node (lf 1053936882281627786) (lf 1026940571136852058) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448523) (lf 9150638997438796218412) (lf 14027448523) (lf 14027448523)) (node (lf 61030076801067) (lf 1130500272888872972) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 3288473609) (lf 3375481) (lf 1071967774337515594) (lf 3288473609)) (node (lf 1080969475564863632) (lf 7896107269240841109532) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990910679573217428) (lf 1117009263874179130) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856716849) (lf 111063426048074) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416376981) (lf 15301640199) (lf 12416376981) (lf 12416376981)) (node (lf 106115691372703) (lf 14362001466) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765570287405265141786) (lf 8412670170690432434248) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141303956299993) (lf 7674755336560062316552) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1581215) (lf 131950724382778) (lf 1581215) (lf 1581215)) (node (lf 15503843523) (lf 126459138850916) (lf 15503843523) (lf 15503843523)) (node (lf 15101321433) (lf 8855446078252865290324) (lf 15101321433) (lf 15101321433)) (node (lf 3227925) (lf 7453178241490100633620) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106507) (lf 3408215) (lf 7674728331454972461094) (lf 106507)) (node (lf 97318390292645) (lf 1080989264223535204) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 8412616117599299239990) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224444023324234498218) (lf 1130494776270176282) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1812127763) (lf 3383707) (lf 8191264203610218119236) (lf 1812127763)) (node (lf 12349374612) (lf 8412670146501176623132) (lf 12349374612) (lf 12349374612)) (node (lf 16577716439) (lf 7896107289032050409536) (lf 16577716439) (lf 16577716439)) (node (lf 9445818464107209818288) (lf 6272523563778688778248) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269787) (lf 94563100622859) (lf 1269787) (lf 1269787)) (node (lf 12953526449) (lf 128655746220096) (lf 12953526449) (lf 12953526449)) (node (lf 6241869909) (lf 8634085142770878251080) (lf 6241869909) (lf 6241869909)) (node (lf 2105565) (lf 7453151215494289850380) (lf 2105565) (lf 2105565))) (node (node (lf 2885984291) (lf 1080969471201902603) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 900814488306401324) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504023779) (lf 8634103164865969160278) (lf 15504023779) (lf 15504023779)) (node (lf 3473693) (lf 6125012669280108625942) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 6494019610548032061466) (lf 1138821)) (node (lf 125905692565637) (lf 128649974611979) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 954857684640301100) (lf 129207314768067) (lf 129207314768067)) (node (lf 129757741858980) (lf 9150612004428334268512) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 774704907278172292) (lf 3490145) (lf 8781650071668893925418) (lf 774704907278172292)) (node (lf 11879702695) (lf 126454307012636) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8486529194683838267446) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 1130514568285077542) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408787) (lf 981870490002604060) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 109962706092076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 8412679173491640680512) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056371) (lf 7674593206973476683784) (lf 2056371) (lf 2056371))) (node (node (lf 10478020865789331144716) (lf 100064886882358) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 16107044940) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338127) (lf 1117010363385823308) (lf 6510338127) (lf 6510338127)) (node (lf 3260675) (lf 828755799320117260) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 999900282681540634) (lf 1409392645)) (node (lf 1400875) (lf 1117009265149542484) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 8855419034664868462636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584145481) (lf 1130500272620437512) (lf 7584145481) (lf 7584145481))) (node (node (lf 1695889) (lf 3309935) (lf 8191291214212866113584) (lf 1695889)) (node (lf 106114751783085) (lf 963856087936090140) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 1026930672914726970) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407411994831) (lf 1130517867491098672) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546408279781031942) (lf 12886040640) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414163272303001642) (lf 117659958689846) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 16711950553) (lf 8855491103254022799424) (lf 16711950553) (lf 16711950553)) (node (lf 7986798647) (lf 936849886690279432) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302683) (lf 9328754746) (lf 1302683) (lf 1302683)) (node (lf 954873085387358340) (lf 136353804124246) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1008928926440472734) (lf 1080992560946430028) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244301) (lf 972881982512627724) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3457357) (lf 7453250308979743342630) (lf 188423)) (node (lf 33538393350187) (lf 1080983766665396314) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695947) (lf 1026920777309962294) (lf 1695947) (lf 1695947)) (node (lf 13355938164705535475754) (lf 1130514566540247052) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1187981) (lf 3506553) (lf 1071975470918910040) (lf 1187981)) (node (lf 1499315) (lf 8486403079600620503068) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 1117012562409111610) (lf 1761367) (lf 1761367)) (node (lf 7583965233) (lf 138003609010270) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563860617) (lf 15436177510) (lf 14563860617) (lf 14563860617)) (node (lf 105565935485086) (lf 15435874362) (lf 105565935485086) (lf 105565935485086)) (node (lf 121510733373595) (lf 8043744296414825070664) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315055288) (lf 7969930263337716285448) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1581213) (lf 954868679756480523) (lf 1581213) (lf 1581213)) (node (lf 126457663258818) (lf 128658296356966) (lf 126457663258818) (lf 126457663258818)) (node (lf 15101305049) (lf 9150639019429028773972) (lf 15101305049) (lf 15101305049)) (node (lf 3211543) (lf 7453250299084138692628) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155211) (lf 3277145) (lf 8191291208715307974694) (lf 1155211)) (node (lf 97318390243469) (lf 1117019160754192486) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 9150485880549023481910) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941613) (lf 138001058578458) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3506559) (lf 8191291228506517274698) (lf 14161191059)) (node (lf 1396146124410372118) (lf 8043744272225569259548) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1777753) (lf 8486403099391829803072) (lf 1777753) (lf 1777753)) (node (lf 958563) (lf 7453115184498247565320) (lf 958563) (lf 958563))) (node (node (lf 32437673615379) (lf 963864887586111532) (lf 32437673615379) (lf 32437673615379)) (node (lf 5033730115) (lf 116561655005256) (lf 5033730115) (lf 5033730115)) (node (lf 6510321741) (lf 8634103157169387765832) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652382) (lf 8781316788803793485836) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11476967587) (lf 109960491532360) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1026915279751823404) (lf 14564270277) (lf 14564270277)) (node (lf 15772475619) (lf 9150639020528540401750) (lf 15772475619) (lf 15772475619)) (node (lf 3162407) (lf 7453232285785140805654) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 909828289865531414) (lf 155653)) (node (lf 15235080355) (lf 1117002668079775816) (lf 15235080355) (lf 15235080355)) (node (lf 114912455598217) (lf 7822284272944942678060) (lf 114912455598217) (lf 114912455598217)) (node (lf 8634112179769926238370) (lf 8486529214475047567450) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 15944059559941) (lf 3473755) (lf 909828291207708714) (lf 15944059559941)) (node (lf 1062946280693907596) (lf 94568469331996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085524113) (lf 8265096208204882935862) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584194661) (lf 1130517866014703642) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 819740903416971292) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 8855419025868775440412) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1053947873035124800) (lf 66526963769431) (lf 66526963769431)) (node (lf 974899) (lf 7969660047360073564168) (lf 974899) (lf 974899))) (node (node (lf 120407060603027) (lf 1026915279751708683) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 126457259802696) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 9150666034429723279432) (lf 15101305051) (lf 15101305051)) (node (lf 17249018049) (lf 6493947545257412608012) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3424567) (lf 7969759136447480545306) (lf 1335435)) (node (lf 10847144907794593103878) (lf 963886877818667092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 1053936877918847020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927719) (lf 8855491123045232099428) (lf 7449927719) (lf 7449927719))) (node (node (lf 90119) (lf 3506533) (lf 909831590145245232) (lf 90119)) (node (lf 16040452267) (lf 7084324429206577840156) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 105558217064506) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897103) (lf 138001461362730) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295408773) (lf 1053928081825431563) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 123156845821996) (lf 16711622839) (lf 16711622839)) (node (lf 136903762043081) (lf 9150566950839874437184) (lf 136903762043081) (lf 136903762043081)) (node (lf 991349) (lf 7674611221371986198536) (lf 991349) (lf 991349))) (node (node (lf 10537361557) (lf 1008906378532012043) (lf 10537361557) (lf 10537361557)) (node (lf 97926090784102505085681668) (lf 125358553464916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 105784551419033653416149022) (lf 1026943867054456908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3482023) (lf 855780695619272716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3457347) (lf 8191291202118238208026) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 1053959967663112203) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 9150593961442522431532) (lf 5436465227) (lf 5436465227)) (node (lf 8121098313) (lf 1130522262853320712) (lf 8121098313) (lf 8121098313))) (node (node (lf 1695903) (lf 3359091) (lf 118760007991384) (lf 1695903)) (node (lf 132503030833297) (lf 7822284264148849655836) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400518164) (lf 123151745384506) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317645164718) (lf 111063023394890) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14429905047) (lf 14228217940) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 128655075131446) (lf 4362575931) (lf 4362575931)) (node (lf 52232909905947) (lf 1008916274136842312) (lf 52232909905947) (lf 52232909905947)) (node (lf 16577781975) (lf 936853185225162760) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819095707) (lf 119856096297018) (lf 12819095707) (lf 12819095707)) (node (lf 13893181635) (lf 131956025983066) (lf 13893181635) (lf 13893181635)) (node (lf 53332555800657) (lf 8634040113371674230868) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211535) (lf 7969903243938975268876) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205138888510980100) (lf 3342673) (lf 909828290939273254) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1053965467436007520) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 8412580088802280210486) (lf 16040845519) (lf 16040845519)) (node (lf 131407546245323) (lf 1130496975025029142) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14026940553) (lf 3391869) (lf 972888582937837642) (lf 14026940553)) (node (lf 12416606373) (lf 1008892084881031196) (lf 12416606373) (lf 12416606373)) (node (lf 14564384979) (lf 1080989262411497530) (lf 14564384979) (lf 14564384979)) (node (lf 141303419363505) (lf 1130534361910591562) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416360585) (lf 16644137080) (lf 12416360585) (lf 12416360585)) (node (lf 175926223011888) (lf 12885524544) (lf 175926223011888) (lf 175926223011888)) (node (lf 9224371956933029675210) (lf 9150548940839411433544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 892989) (lf 6051198665889813790732) (lf 892989) (lf 892989))) (node (node (lf 1581201) (lf 981890281211904064) (lf 1581201) (lf 1581201)) (node (lf 48933703852101) (lf 136355548954736) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397716005191888) (lf 9150566962934502342742) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162395) (lf 972878684514615316) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155659) (lf 3260715) (lf 936853186164686870) (lf 155659)) (node (lf 1315075282931302404) (lf 117657073008716) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 99739700883462732043010058) (lf 9150449846254446313516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693637) (lf 8855473103149164445786) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3244383) (lf 972881984525893674) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 109961632350236) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 8265105215404137693238) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7315693613) (lf 138001461313572) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182981046450943836164) (lf 864776899690758172) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 9150593952646429409308) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 8265096213702441074752) (lf 66526426865737) (lf 66526426865737)) (node (lf 13651122103079349665842) (lf 828747002958528520) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 981871590655615114) (lf 1053936880133685292) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1728707) (lf 14227767372) (lf 1728707) (lf 1728707)) (node (lf 15101304989) (lf 1026937269984591948) (lf 15101304989) (lf 15101304989)) (node (lf 1157561459784024256) (lf 7674539165976971395084) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1597603) (lf 3440955) (lf 7674638252865355120666) (lf 1597603)) (node (lf 127005875298467) (lf 1026937269984591883) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 8412670155297269645356) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 9150639029324633423974) (lf 16040911015) (lf 16040911015))) (node (node (lf 385055) (lf 3391851) (lf 7674728336952530599984) (lf 385055)) (node (lf 1450033) (lf 8412490002516081475612) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1035933474257109050) (lf 14698602707) (lf 14698602707)) (node (lf 7449927727) (lf 1130525563669954602) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295408773) (lf 11543085063) (lf 14295408773) (lf 14295408773)) (node (lf 1581241) (lf 131952938975276) (lf 1581241) (lf 1581241)) (node (lf 136904298930389) (lf 9150593972437638709312) (lf 136904298930389) (lf 136904298930389)) (node (lf 991351) (lf 7231916385199915925512) (lf 991351) (lf 991351))) (node (node (lf 10537312397) (lf 1053942377691824182) (lf 10537312397) (lf 10537312397)) (node (lf 125907571876035) (lf 136353669906516) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025162911) (lf 1117015860944044108) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211529) (lf 104465953816588) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 7453232293481722200100) (lf 10000375941)) (node (lf 783720904639398026) (lf 1008926169741606923) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 9150611975841031946284) (lf 7449731147) (lf 7449731147)) (node (lf 61030211084331) (lf 1130488178260787212) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1140957193) (lf 3506547) (lf 972885284000301124) (lf 1140957193)) (node (lf 1080961229026328720) (lf 9150449837458353291292) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311307415701) (lf 136347495530554) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 138003608961118) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 963870386419851410) (lf 14630871130) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575901) (lf 13422362682) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955625000986) (lf 7896161336625625464904) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2039929) (lf 7674728314962298044424) (lf 2039929) (lf 2039929))) (node (node (lf 14966841503) (lf 128649974464523) (lf 14966841503) (lf 14966841503)) (node (lf 15503843529) (lf 128657893703776) (lf 15503843529) (lf 15503843529)) (node (lf 1585320401323098192) (lf 8855419056655101018196) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326223) (lf 6124994653782087483412) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13490069641) (lf 3473749) (lf 1071957877524906022) (lf 13490069641)) (node (lf 90673421238059478307651596) (lf 1053967664244621323) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 7896107283534492270646) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411765419) (lf 1130514567211335702) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 3506557) (lf 999917877283504216) (lf 1204243)) (node (lf 12349489300) (lf 1116978477548535836) (lf 12349489300) (lf 12349489300)) (node (lf 14564384919) (lf 1117021358502264890) (lf 14564384919) (lf 14564384919)) (node (lf 1153054011731837136) (lf 1130525566756962392) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1777801) (lf 94567328596012) (lf 1777801) (lf 1777801)) (node (lf 12953575609) (lf 123158187999296) (lf 12953575609) (lf 12953575609)) (node (lf 9224371956382669815962) (lf 9150566955237920948296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056429) (lf 828743704692031500) (lf 2056429) (lf 2056429))) (node (node (lf 1008911880251736208) (lf 1026926277485690944) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 48933166948361) (lf 8412535047308448284716) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778806307) (lf 8855446079352376918102) (lf 6778806307) (lf 6778806307)) (node (lf 3293467) (lf 7969903248337021779988) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 7453223280784909303834) (lf 548883)) (node (lf 15369281699) (lf 123154631229516) (lf 15369281699) (lf 15369281699)) (node (lf 120410416439491) (lf 8633977040986658373676) (lf 120410416439491) (lf 120410416439491)) (node (lf 107598678076771388835266596) (lf 8486529217773582450784) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 702640716170477700) (lf 3375457) (lf 8191264189316566958122) (lf 702640716170477700)) (node (lf 7449468971) (lf 119857237147676) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898621072) (lf 8412697182392592056374) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 15906726061) (lf 101166210785318) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 963856087935844363) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 100067101294636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987498056) (lf 9150539929242110165056) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023603) (lf 828753600028393480) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 864791188308672523) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 15301640268) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 1117009263874179148) (lf 53332690034775) (lf 53332690034775)) (node (lf 3219847) (lf 7231871351402665394188) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 909828290133966874) (lf 1409359877)) (node (lf 126456052375714) (lf 1053958870366240852) (lf 126456052375714) (lf 126456052375714)) (node (lf 51132727140365) (lf 9150548925446248644652) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121016421) (lf 1130480481410842632) (lf 8121016421) (lf 8121016421))) (node (node (lf 1187979) (lf 3539307) (lf 8191264192615101841456) (lf 1187979)) (node (lf 11216124826914795126800) (lf 8412535038512355262492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 963880277192015930) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090799) (lf 138001461411888) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256632915856606773254) (lf 475147) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 33539064487979) (lf 109963377180726) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 9150611986836148224064) (lf 16711885013) (lf 16711885013)) (node (lf 974951) (lf 104465953783816) (lf 974951) (lf 974951))) (node (node (lf 2080595991) (lf 105562444922938) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 126458199326806) (lf 125907571875973) (lf 125907571875973)) (node (lf 8265145767599913156766) (lf 1117018059967332428) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326217) (lf 972878683977744396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 909831589339938852) (lf 13221666949)) (node (lf 1053937981793255562) (lf 1053962166686400523) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712335) (lf 9150666019036560490540) (lf 1712335) (lf 1712335)) (node (lf 61030076604459) (lf 138001058463756) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 3408249) (lf 972891881070067792) (lf 5435957257)) (node (lf 1466419) (lf 8043681221830785957916) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 1008923970718318650) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7584194641) (lf 138002266832970) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237129) (lf 15301640203) (lf 1237129) (lf 1237129)) (node (lf 864796144030826654) (lf 14630469690) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610379350219) (lf 8486457146985404858440) (lf 122610379350219) (lf 122610379350219)) (node (lf 141303956054201) (lf 7969903241739952013320) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1843359) (lf 136348770959418) (lf 1843359) (lf 1843359)) (node (lf 15503909059) (lf 128658162139236) (lf 15503909059) (lf 15503909059)) (node (lf 141302345490641) (lf 9150593983432754987092) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277077) (lf 7453223277486374420500) (lf 3277077) (lf 3277077)))) (node (node (node (lf 221195) (lf 3424599) (lf 8191237165519779430438) (lf 221195)) (node (lf 97318390292621) (lf 1117018061242564708) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 8486403093894271664182) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224444023324234301610) (lf 765696606900404250) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3408255) (lf 7969930296323065118788) (lf 10134659219)) (node (lf 1499191) (lf 8486457122796149047324) (lf 1499191) (lf 1499191)) (node (lf 14967038103) (lf 8043681241621995257920) (lf 14967038103) (lf 14967038103)) (node (lf 1153054011731607728) (lf 828739306377019400) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 32437673631771) (lf 94567328743468) (lf 32437673631771) (lf 32437673631771)) (node (lf 17248559281) (lf 131954281152576) (lf 17248559281) (lf 17248559281)) (node (lf 6241869901) (lf 8855446071655795523656) (lf 6241869901) (lf 6241869901)) (node (lf 1941725) (lf 7674512144379207122956) (lf 1941725) (lf 1941725))) (node (node (lf 2886000675) (lf 1080969473014235200) (lf 2886000675) (lf 2886000675)) (node (lf 5436416009) (lf 94563100737580) (lf 5436416009) (lf 5436416009)) (node (lf 15772459235) (lf 8855464093750886432854) (lf 15772459235) (lf 15772459235)) (node (lf 3490077) (lf 7453223278585886048278) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 828755800259641370) (lf 1204357)) (node (lf 15369281669) (lf 128652189450316) (lf 15369281669) (lf 15369281669)) (node (lf 981897982089117834) (lf 981879282807177260) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 125909249589412) (lf 8855491120846208843872) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 139275) (lf 3514795) (lf 104465954111536) (lf 139275)) (node (lf 12819243183) (lf 128653330300956) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 8855464076158700388406) (lf 5704933443) (lf 5704933443)) (node (lf 1957999) (lf 1130517866820010022) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 1008892084880637963) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 11543347244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043093) (lf 9150548936441364922432) (lf 136903762043093) (lf 136903762043093)) (node (lf 1859795) (lf 8191102041038283653128) (lf 1859795) (lf 1859795))) (node (node (lf 10478164998020038606868) (lf 954863185889493046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 55530505183301) (lf 16643981388) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338079) (lf 1008926169741606988) (lf 6510338079) (lf 6510338079)) (node (lf 3285391) (lf 855777397084340236) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 909831588668850202) (lf 2483134469)) (node (lf 58827026571307) (lf 981902375839809622) (lf 58827026571307) (lf 58827026571307)) (node (lf 100344827939109294114947084) (lf 9150566939844758159404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121016393) (lf 138001058430984) (lf 8121016393) (lf 8121016393))) (node (node (lf 1302667) (lf 3342703) (lf 8781623053369664536624) (lf 1302667)) (node (lf 132503030849709) (lf 981870486714007580) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 1080973869248479290) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407411994799) (lf 1130525564072607792) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12282159251) (lf 13422911560) (lf 12282159251) (lf 12282159251)) (node (lf 1414163272303001626) (lf 119858981978166) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 16711885001) (lf 9150639008433912496192) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 972878683709308936) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302679) (lf 116553870163979) (lf 1302679) (lf 1302679)) (node (lf 1026930679425286276) (lf 123159932829786) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1004422578034032798) (lf 1117021358502264908) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260685) (lf 999903580276899852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3490125) (lf 828759099599880230) (lf 319495)) (node (lf 26941055131661) (lf 1117012563684425818) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 7379562420672666271798) (lf 14966972619) (lf 14966972619)) (node (lf 13355938164705535279146) (lf 1130496974890811412) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11879456909) (lf 3539321) (lf 1071978769453793374) (lf 11879456909)) (node (lf 1466531) (lf 8855337961075482624028) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1026943867054456890) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510795824) (lf 138004682752110) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14564139159) (lf 15704342539) (lf 14564139159) (lf 14564139159)) (node (lf 864796144030826654) (lf 15704342586) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066955) (lf 8265105225299742343240) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905708208312) (lf 8191327221019652587528) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1843357) (lf 954868683447631936) (lf 1843357) (lf 1843357)) (node (lf 126458200129730) (lf 131956831289446) (lf 126458200129730) (lf 126458200129730)) (node (lf 15101305041) (lf 9150666041026793046100) (lf 15101305041) (lf 15101305041)) (node (lf 3227927) (lf 7453277320681902964756) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1269899) (lf 3342681) (lf 828759099868315690) (lf 1269899)) (node (lf 130304007577765) (lf 1080992560946429963) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298454544) (lf 1026920777310109750) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194667) (lf 138001461231642) (lf 7584194667) (lf 7584194667))) (node (node (lf 10403111059) (lf 3539327) (lf 8781587038866296668234) (lf 10403111059)) (node (lf 1396180759362289702) (lf 8412679153700431380508) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332287348821) (lf 9150485886046581620800) (lf 53332287348821) (lf 53332287348821)) (node (lf 958547) (lf 7674476113383164837896) (lf 958547) (lf 958547))) (node (node (lf 50031738740763) (lf 981879282806915083) (lf 50031738740763) (lf 50031738740763)) (node (lf 5570650179) (lf 117661166649416) (lf 5570650179) (lf 5570650179)) (node (lf 6510321693) (lf 9150611991234194735176) (lf 6510321693) (lf 6510321693)) (node (lf 25636552814) (lf 855766401967898636) (lf 25636552814) (lf 25636552814))) (node (node (lf 12013838499) (lf 954873077803057163) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 1035922479140782124) (lf 13490495625) (lf 13490495625)) (node (lf 15504007363) (lf 9150666042126304673878) (lf 15504007363) (lf 15504007363)) (node (lf 3211559) (lf 7674593214670058078230) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 936849887629803542) (lf 286725)) (node (lf 12013887651) (lf 116553870311435) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211803272) (lf 8265006130714777223212) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1876069) (lf 8634103167064992415834) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3490139) (lf 936849888971980842) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 100066027552796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178546321) (lf 8412670160794827784246) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584194637) (lf 999883787524096026) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 85765799510027) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 9150566931048665137180) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 1116998268757835840) (lf 66526426882121) (lf 66526426882121)) (node (lf 811091) (lf 855766401699463176) (lf 811091) (lf 811091))) (node (node (lf 120407194820755) (lf 1026915282369413164) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161584323) (lf 128656283091016) (lf 14161584323) (lf 14161584323)) (node (lf 14832853205) (lf 963886874261880908) (lf 14832853205) (lf 14832853205)) (node (lf 17248952545) (lf 828747003226963980) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3522871) (lf 8191120065332397817882) (lf 1597579)) (node (lf 10847144912193109417990) (lf 981901273039798283) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 1080958476085723180) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911075) (lf 9150639028225121796196) (lf 16040911075) (lf 16040911075))) (node (node (lf 253963) (lf 3309929) (lf 972881984928546864) (lf 253963)) (node (lf 12819226791) (lf 7379472334386467536924) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 954868679756480570) (lf 14698586323) (lf 14698586323)) (node (lf 7449960551) (lf 1130514568553513002) (lf 7449960551) (lf 7449960551))) (node (node (lf 1745045) (lf 1053928084040663068) (lf 1745045) (lf 1745045)) (node (lf 12953526455) (lf 125355869110316) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 8412724209487914467392) (lf 14564384969) (lf 14564384969)) (node (lf 958565) (lf 7969759126551875895304) (lf 958565) (lf 958565))) (node (node (lf 10537361549) (lf 1008906381418037302) (lf 10537361549) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 126458065109076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195735) (lf 1035951066443415628) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 7453277316283856453644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 8781587012478017601562) (lf 10000343173)) (node (lf 129204361732267) (lf 1053959969877868630) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 8486529189186280128556) (lf 6376005711) (lf 6376005711)) (node (lf 1621357445350457416) (lf 1130525561388253192) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1695919) (lf 3391859) (lf 122058542874718) (lf 1695919)) (node (lf 132504104607889) (lf 7896071240443822080028) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307530437) (lf 125351037075514) (lf 119311307530437) (lf 119311307530437)) (node (lf 1076488969238724782) (lf 138002266783818) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118208171532435) (lf 14362001419) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 131953610063926) (lf 4094124077) (lf 4094124077)) (node (lf 52232909840411) (lf 1053952271081635912) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577781943) (lf 972881982244192264) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579355) (lf 125351036928011) (lf 14966579355) (lf 14966579355)) (node (lf 14430052547) (lf 136354072559706) (lf 14430052547) (lf 14430052547)) (node (lf 12986944728738600517712) (lf 8855401042256591503444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 8191264172823892541452) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188989884648439812) (lf 3375445) (lf 936849888703545382) (lf 1188989884648439812)) (node (lf 33538393350157) (lf 1080987063388209163) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 9150449851752004452406) (lf 1712209) (lf 1712209)) (node (lf 130307900137643) (lf 1130500273559961622) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1450129) (lf 3416479) (lf 999910180702109770) (lf 1450129)) (node (lf 12013838485) (lf 1026906483658948636) (lf 12013838485) (lf 12013838485)) (node (lf 14967054551) (lf 1117018059967332410) (lf 14967054551) (lf 14967054551)) (node (lf 132507191877809) (lf 999913474338046032) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563844233) (lf 819749693805658123) (lf 14563844233) (lf 14563844233)) (node (lf 21475369020) (lf 116561118134336) (lf 21475369020) (lf 21475369020)) (node (lf 9224371956933029675162) (lf 8265123239698251857992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 761917) (lf 6124985642184786214924) (lf 761917) (lf 761917))) (node (node (lf 1843345) (lf 1008911876090232843) (lf 1843345) (lf 1843345)) (node (lf 5436416069) (lf 819749694074175532) (lf 5436416069) (lf 5436416069)) (node (lf 1859683) (lf 8412724221582542372950) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 909831588266197012) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3309867) (lf 972881983183716374) (lf 286731)) (node (lf 10773348923200854310916) (lf 119852807847947) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 900814488574951468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693605) (lf 8855491117547673960538) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 3277151) (lf 999903582290165802) (lf 95118293082253)) (node (lf 3288719399) (lf 10469605404) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360086160) (lf 8412679167994082541622) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7315497005) (lf 1130514568150859812) (lf 7315497005) (lf 7315497005))) (node (node (lf 1243039678052057092) (lf 85771235721244) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841239) (lf 8634103132980131954716) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 8412670166292385923136) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056439) (lf 7453178234893030866952) (lf 2056439) (lf 2056439))) (node (node (lf 981870491076804746) (lf 1080958477897957420) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1859779) (lf 14362001484) (lf 1859779) (lf 1859779)) (node (lf 14832803997) (lf 1035944469373550668) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 8191048000041778364428) (lf 3162371) (lf 3162371)))) (node (node (node (lf 873787397950750852) (lf 3473723) (lf 8191147086930162090010) (lf 873787397950750852)) (node (lf 127005875364007) (lf 1026937272601968724) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 8634031084182186917932) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 9150666050922397696102) (lf 16577781927) (lf 16577781927))) (node (node (lf 647199) (lf 3441003) (lf 7969876242132420296752) (lf 647199)) (node (lf 62126769446957) (lf 8633850931400998748188) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 1116998268757737530) (lf 14430134467) (lf 14430134467)) (node (lf 110620845065368920025317422) (lf 1130534359763107882) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1237015) (lf 11543085067) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 136350985551916) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 8486529200181396406336) (lf 15101272277) (lf 15101272277)) (node (lf 8121147495) (lf 7453277314084833198088) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832345229) (lf 1080963973643681803) (lf 14832345229) (lf 14832345229)) (node (lf 125908377182403) (lf 119861129461846) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099727) (lf 1035953265466703948) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 882806691430170636) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 828755800930730020) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1008926172627337306) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 8634112148975479734316) (lf 7449862223) (lf 7449862223)) (node (lf 59930565173291) (lf 1130496974353940492) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 3288473613) (lf 3539315) (lf 936859785516154954) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 900805692481929244) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510330671253) (lf 963886874261880890) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211025) (lf 138004682702958) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237141) (lf 15033171979) (lf 1237141) (lf 1237141)) (node (lf 4094009373) (lf 622650) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955624935450) (lf 8043735289215570313288) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 8121147481) (lf 7969876220142187741192) (lf 8121147481) (lf 8121147481))) (node (node (lf 1302685) (lf 128652189450298) (lf 1302685) (lf 1302685)) (node (lf 15503909065) (lf 131956428636256) (lf 15503909065) (lf 15503909065)) (node (lf 123710025212113) (lf 8412724220483030745172) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178773) (lf 855766402504769556) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109960827576452) (lf 3490133) (lf 909831589474156582) (lf 109960827576452)) (node (lf 90673421238057828838834188) (lf 1053967666459263076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 8043681236124437119030) (lf 53331750395977) (lf 53331750395977)) (node (lf 129207851638955) (lf 1130517865746268182) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1543675923) (lf 3539325) (lf 1071975471321563224) (lf 1543675923)) (node (lf 101167016476820) (lf 8043735265026314502172) (lf 101167016476820) (lf 101167016476820)) (node (lf 14967038163) (lf 900825483691229248) (lf 14967038163) (lf 14967038163)) (node (lf 1153054011731837104) (lf 1130534363252768862) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1777849) (lf 864785690750451723) (lf 1777849) (lf 1777849)) (node (lf 12953575601) (lf 125357211287616) (lf 12953575601) (lf 12953575601)) (node (lf 1810525) (lf 8412724213885960978504) (lf 1810525) (lf 1810525)) (node (lf 2056413) (lf 855765302456254476) (lf 2056413) (lf 2056413))) (node (node (lf 1335331) (lf 1053947873035026443) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 9150404810258172526636) (lf 4899512329) (lf 4899512329)) (node (lf 7181492323) (lf 9150593984532266614870) (lf 7181492323) (lf 7181492323)) (node (lf 3375389) (lf 8191264177221939052564) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548899) (lf 3522861) (lf 828753601236353050) (lf 548899)) (node (lf 11611185285) (lf 125351037075467) (lf 11611185285) (lf 11611185285)) (node (lf 129206509461699) (lf 8855337969871575646252) (lf 129206509461699) (lf 129206509461699)) (node (lf 125909316706469) (lf 8634103170363527299168) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 774698310208405636) (lf 3408225) (lf 8781559999676346351658) (lf 774698310208405636)) (node (lf 7449468967) (lf 123155772080156) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 138001058676774) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537312403) (lf 963856091493089308) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 11543199788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987481672) (lf 8043744292016778559552) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2056419) (lf 7231871349203642138632) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069845) (lf 900819990360948790) (lf 51129237069845) (lf 51129237069845)) (node (lf 42336097181763) (lf 15435874380) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510338139) (lf 981902372551442508) (lf 6510338139) (lf 6510338139)) (node (lf 3227907) (lf 7453232280287582666764) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 936849887898239002) (lf 2483101701)) (node (lf 126456052433063) (lf 1080980466318344203) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928820162573) (lf 8265123224305089069100) (lf 59928820162573) (lf 59928820162573)) (node (lf 6913040457) (lf 1130488177992351752) (lf 6913040457) (lf 6913040457))) (node (node (lf 1302673) (lf 3162479) (lf 8781560002974881234992) (lf 1302673)) (node (lf 91882494649641645491191824) (lf 864776894657544220) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8043744303020015894674) (lf 981894675969933370) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192058063) (lf 1130514568956166192) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777031044682629126) (lf 1138746) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33539064422427) (lf 12214435894) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930377) (lf 8634112159970596012096) (lf 136904298930377) (lf 136904298930377)) (node (lf 974935) (lf 882806691161735176) (lf 974935) (lf 974935))) (node (node (lf 6375596059) (lf 109955995090955) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 128657222615126) (lf 125908377182341) (lf 125908377182341)) (node (lf 1008928926708973726) (lf 1053968763756265548) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178765) (lf 909831587729326092) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 972881984123240484) (lf 13221798021)) (node (lf 1417261) (lf 1053962168901124186) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 864791188308705334) (lf 14966989007) (lf 14966989007)) (node (lf 58830516477995) (lf 104463000838156) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5436219409) (lf 3424633) (lf 999913478834339920) (lf 5436219409)) (node (lf 3959873587) (lf 8265042150715703230492) (lf 3959873587) (lf 3959873587)) (node (lf 990909030104334484) (lf 1117010363385823290) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7584194609) (lf 138002669486160) (lf 7584194609) (lf 7584194609))) (node (node (lf 1515671) (lf 15301959780) (lf 1515671) (lf 1515671)) (node (lf 105565935550638) (lf 15033172026) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610379350171) (lf 8634031099575349706824) (lf 122610379350171) (lf 122610379350171)) (node (lf 140754200477912) (lf 8191264170624869285896) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 15101075615) (lf 105558217064459) (lf 15101075615) (lf 15101075615)) (node (lf 15503909071) (lf 131956697071716) (lf 15503909071) (lf 15503909071)) (node (lf 15101321425) (lf 8855464092651374805076) (lf 15101321425) (lf 15101321425)) (node (lf 3326229) (lf 828753600833699860) (lf 3326229) (lf 3326229)))) (node (node (node (lf 352267) (lf 3490135) (lf 7674755353052736733222) (lf 352267)) (node (lf 95119232770189) (lf 1053968765970890854) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 8633977046484216512566) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224435015574619766954) (lf 1130496975293464602) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10403094675) (lf 3441023) (lf 8191291225207982391364) (lf 10403094675)) (node (lf 30239992635415) (lf 8855392004271011168284) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 8265042170506912530496) (lf 16577650839) (lf 16577650839)) (node (lf 1153054011597390000) (lf 855760904141242376) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 32437539397651) (lf 954857684640038923) (lf 32437539397651) (lf 32437539397651)) (node (lf 1153027620231119024) (lf 136352327729216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241869853) (lf 9150593976835685220424) (lf 6241869853) (lf 6241869853)) (node (lf 140754267504860) (lf 7969660049559096819724) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 3422904355) (lf 1116998270033264704) (lf 3422904355) (lf 3422904355)) (node (lf 5973286921) (lf 954857684640153644) (lf 5973286921) (lf 5973286921)) (node (lf 15369789635) (lf 9150611998930776129622) (lf 15369789635) (lf 15369789635)) (node (lf 3522845) (lf 828753600967917590) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 855777398023864346) (lf 1335429)) (node (lf 1026915284114751620) (lf 131948912148491) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053955576127045770) (lf 1008900880974053420) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1062975421309026468) (lf 9150639026026098540640) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 253969) (lf 3391845) (lf 882806693846089776) (lf 253969)) (node (lf 16040468655) (lf 131951865233436) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 9150611981338590085174) (lf 5704933395) (lf 5704933395)) (node (lf 62129856929895) (lf 1130525563401519142) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1286293) (lf 1008892087766876188) (lf 1286293) (lf 1286293)) (node (lf 9076653868811560468630) (lf 116559775957036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 8265123235300205346880) (lf 14564384981) (lf 14564384981)) (node (lf 1859763) (lf 855777396815904776) (lf 1859763) (lf 1859763))) (node (node (lf 10478164998020038606860) (lf 963870385144250422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55531042054213) (lf 117661971955796) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087639) (lf 1026940568519524428) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 7231889365801174908940) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 936853186433122330) (lf 4630618117)) (node (lf 58827831877675) (lf 1008923970718318603) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939107644646129676) (lf 8412724198492798189612) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121098341) (lf 138001461084168) (lf 8121098341) (lf 8121098341))) (node (node (lf 1433739) (lf 3375473) (lf 107764891713604) (lf 1433739)) (node (lf 132504104607919) (lf 1026906483658801180) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726248130400632900) (lf 1117002666804314170) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796814) (lf 1130534360165761072) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14429642899) (lf 622603) (lf 14429642899) (lf 14429642899)) (node (lf 1414163272302936090) (lf 123157516910646) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9150593986187843240136) (lf 9150666030031676768320) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16712130791) (lf 999900281473581064) (lf 16712130791) (lf 16712130791))) (node (node (lf 1564831) (lf 116557561364538) (lf 1564831) (lf 1564831)) (node (lf 8412670170696942895236) (lf 125358956118106) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 1117024657037197388) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 7453367388276404027404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3457359) (lf 7453277330577507614758) (lf 1122313)) (node (lf 59926672416811) (lf 1026943867054456843) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 7822284278442500816950) (lf 16040714443) (lf 16040714443)) (node (lf 13355929156955920744490) (lf 138001461182484) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 14026940557) (lf 3187075) (lf 909834889619652676) (lf 14026940557)) (node (lf 1466515) (lf 9150485866255372320796) (lf 1466515) (lf 1466515)) (node (lf 52232641470487) (lf 1117015860944044090) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507192107217) (lf 1130517869235929162) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220745) (lf 15704612970) (lf 1220745) (lf 1220745)) (node (lf 105015575691422) (lf 16107044922) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245066907) (lf 8412679177889687191624) (lf 122610245066907) (lf 122610245066907)) (node (lf 140754200232120) (lf 8781623031379431981064) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12953297041) (lf 963875879145439243) (lf 12953297041) (lf 12953297041)) (node (lf 126458200178888) (lf 136354877866086) (lf 126458200178888) (lf 126458200178888)) (node (lf 15101272273) (lf 8265123247394833252438) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 104465953882132) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1400971) (lf 3359067) (lf 855780697632538666) (lf 1400971)) (node (lf 130304007577741) (lf 1080992562758418538) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595529) (lf 1035927976699068470) (lf 132505178595529) (lf 132505178595529)) (node (lf 7315742821) (lf 909811794976522266) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013723795) (lf 10469212171) (lf 8781623070961850581072) (lf 12013723795)) (node (lf 1396180759362289686) (lf 9150548916650155622428) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 48934106603593) (lf 954868679756578880) (lf 48934106603593) (lf 48934106603593)) (node (lf 958515) (lf 7969624018563054534664) (lf 958515) (lf 958515))) (node (node (lf 85232590831888008332066826) (lf 981879286095626284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 119860189937736) (lf 6644392003) (lf 6644392003)) (node (lf 6241820749) (lf 9150620998433449492552) (lf 6241820749) (lf 6241820749)) (node (lf 25636552798) (lf 7453160222693544607756) (lf 25636552798) (lf 25636552798))) (node (node (lf 15235063971) (lf 963880280748900424) (lf 15235063971) (lf 15235063971)) (node (lf 14564335817) (lf 1116987273641410604) (lf 14564335817) (lf 14564335817)) (node (lf 15504007331) (lf 8412724223781565628506) (lf 15504007331) (lf 15504007331)) (node (lf 3227943) (lf 7453250300183650320406) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 1071957876451164182) (lf 548869)) (node (lf 15235113123) (lf 116557561364556) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 8412580083304722071596) (lf 1663051) (lf 1663051)) (node (lf 7315693667) (lf 8855464095949909688410) (lf 7315693667) (lf 7315693667))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 909831589742592042) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 10469457948) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 8486457137089800208438) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194605) (lf 1130525562596212762) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 85771235573788) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8412724189696705167388) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 7896161332227578953792) (lf 53332287332425) (lf 53332287332425)) (node (lf 811059) (lf 7231799291609604079624) (lf 811059) (lf 811059))) (node (node (lf 711654513434574986) (lf 1035922481624170540) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 131954818023496) (lf 15235326147) (lf 15235326147)) (node (lf 14832853149) (lf 981901273039798348) (lf 14832853149) (lf 14832853149)) (node (lf 17248952513) (lf 855768600991186956) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335443) (lf 3359035) (lf 8781415875692177211418) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 981901276328181844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140427) (lf 1116987273641558060) (lf 51132727140427) (lf 51132727140427)) (node (lf 15504007335) (lf 9150666049822886068324) (lf 15504007335) (lf 15504007335))) (node (node (lf 385035) (lf 3342697) (lf 999903582692818992) (lf 385035)) (node (lf 16040452263) (lf 774704902915325980) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1008911876090232890) (lf 14295916739) (lf 14295916739)) (node (lf 7449960527) (lf 1130517867088445482) (lf 7449960527) (lf 7449960527))) (node (node (lf 10537312389) (lf 1080949681804935196) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 126455380754476) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885015) (lf 8486511185782886891584) (lf 16711885015) (lf 16711885015)) (node (lf 958549) (lf 828759097586614280) (lf 958549) (lf 958549))) (node (node (lf 14832345243) (lf 1026920777309929483) (lf 14832345243) (lf 14832345243)) (node (lf 97926681115941660810297348) (lf 128657088397396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025195727) (lf 1053965465221333068) (lf 123710025195727) (lf 123710025195727)) (node (lf 3383707) (lf 7674638245168773726220) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 8781650062872800903194) (lf 11074084997)) (node (lf 129204227498147) (lf 1080981565829988363) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 8634103141776224976940) (lf 7449747535) (lf 7449747535)) (node (lf 1621361844068073544) (lf 666609718516678668) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 927837191354318986) (lf 3424627) (lf 130854635896942) (lf 927837191354318986)) (node (lf 864788446912544912) (lf 8265006121918684200988) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 126450682921018) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 138002669437008) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 14362435670) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 136351656640566) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 1080973869248512072) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 999903580008464392) (lf 16577650871) (lf 16577650871))) (node (node (lf 12819095703) (lf 125353654517818) (lf 12819095703) (lf 12819095703)) (node (lf 15503794371) (lf 125359358771296) (lf 15503794371) (lf 15503794371)) (node (lf 1585320401457348696) (lf 9150548947436481200212) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260687) (lf 8781587004781436207116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1188989885118226438) (lf 3391829) (lf 972878685722574886) (lf 1188989885118226438)) (node (lf 59926403915789) (lf 1080987065200279648) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 900819986133090358) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407411962059) (lf 138001058545686) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1712273) (lf 3441021) (lf 1071967774740168778) (lf 1712273)) (node (lf 12416491669) (lf 1035913683047907356) (lf 12416491669) (lf 12416491669)) (node (lf 135804653084887) (lf 1117019159478976570) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057660081) (lf 1130525566220091472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139157) (lf 819749699509993516) (lf 14564139157) (lf 14564139157)) (node (lf 175926223011888) (lf 117660629778496) (lf 175926223011888) (lf 175926223011888)) (node (lf 9224371956933029609626) (lf 8412697192288196706376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711431637323710524) (lf 6272559594774731063308) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1843393) (lf 1008911878976176192) (lf 1843393) (lf 1843393)) (node (lf 44535120437257) (lf 7084369473998944649260) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913040483) (lf 8486511197877514797142) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 7453367392674450538516) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3326251) (lf 7453367393773962166294) (lf 548875)) (node (lf 11611185315) (lf 119856096297036) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385855918090) (lf 7822320301741961707564) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 6778560549) (lf 9150639022727563657306) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 3318163) (lf 1071961176328224810) (lf 95118293049477)) (node (lf 7449485359) (lf 116558702215196) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670224) (lf 8855401025763917086774) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175177963) (lf 1130496976098770982) (lf 16175177963) (lf 16175177963))) (node (node (lf 1243039678521843716) (lf 954848888546885643) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 105015642742935) (lf 8855464061865049227292) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565960) (lf 8486457142587358347328) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023651) (lf 7969687068957837836296) (lf 2023651) (lf 2023651))) (node (node (lf 981871590588432522) (lf 1116987274916986924) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 14630469708) (lf 14161633475) (lf 14161633475)) (node (lf 1008927827197329564) (lf 1053958868151468108) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 8781343810401557757964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3506491) (lf 104465953931290) (lf 1089541)) (node (lf 100067236438178) (lf 1035944471856726100) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928551710733) (lf 9150539918246993887276) (lf 59928551710733) (lf 59928551710733)) (node (lf 1108016365720846502) (lf 9150666053121420951658) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 3457387) (lf 7674755358550294872112) (lf 647215)) (node (lf 11215908654132681342992) (lf 9150359765465805717532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 109956263641146) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090855) (lf 138001058758704) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47832446984211) (lf 11543863340) (lf 47832446984211) (lf 47832446984211)) (node (lf 2039993) (lf 12214288438) (lf 2039993) (lf 2039993)) (node (lf 136903762026697) (lf 8634103152771341254720) (lf 136903762026697) (lf 136903762026697)) (node (lf 8121147479) (lf 7674638242969750470664) (lf 8121147479) (lf 8121147479))) (node (node (lf 990878240020267148) (lf 1080963975456096310) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377215173) (lf 123159664394326) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610245099679) (lf 1053967664244621388) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260681) (lf 909828289194442764) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 7453250307880231714852) (lf 13221601413)) (node (lf 1053937981860438154) (lf 1026940568519524363) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12322920488879407095882) (lf 8855491092258906521644) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 61030076801099) (lf 792710508083281932) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5435957261) (lf 3252619) (lf 972888582535184458) (lf 5435957261)) (node (lf 1080969475564880016) (lf 7822320292945868685340) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990910679573217476) (lf 1008922871206674490) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7584210993) (lf 138001864179780) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659209) (lf 15033524320) (lf 10134659209) (lf 10134659209)) (node (lf 106115691372719) (lf 14227767354) (lf 106115691372719) (lf 106115691372719)) (node (lf 12765561280206010400794) (lf 8265096218100487585864) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1693419988264583256) (lf 8191237149027105013768) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12953313437) (lf 131948912001035) (lf 12953313437) (lf 12953313437)) (node (lf 14430101699) (lf 136354475212896) (lf 14430101699) (lf 14430101699)) (node (lf 15101321437) (lf 8634085149367948017748) (lf 15101321437) (lf 15101321437)) (node (lf 3195157) (lf 7453160227091591118868) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138699) (lf 3359063) (lf 999903582021730342) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 1080989262411497483) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843418185) (lf 8265042165009354391606) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224444023324234498250) (lf 1130525562327777302) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812111379) (lf 3359103) (lf 7674755369545411149892) (lf 1812111379)) (node (lf 11946721428) (lf 8265096193911231774748) (lf 11946721428) (lf 11946721428)) (node (lf 14430134423) (lf 7822320312737077985344) (lf 14430134423) (lf 14430134423)) (node (lf 1085498367919390896) (lf 5460866824533992112136) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 972878684649324680) (lf 864785695783780396) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 17248559295) (lf 126456722931776) (lf 17248559295) (lf 17248559295)) (node (lf 6510321755) (lf 8486511190180933402696) (lf 6510321755) (lf 6510321755)) (node (lf 2105581) (lf 7231790286609372577804) (lf 2105581) (lf 2105581))) (node (node (lf 2617548835) (lf 1053947875249963072) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 864785690750566444) (lf 5973352521) (lf 5973352521)) (node (lf 6913024067) (lf 8486529212276024311894) (lf 6913024067) (lf 6913024067)) (node (lf 3391773) (lf 8781559987581718446100) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 7453232287984164061210) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 125353654517836) (lf 15369347237) (lf 15369347237)) (node (lf 129207314800843) (lf 9150485875051465343020) (lf 129207314800843) (lf 129207314800843)) (node (lf 129757741859012) (lf 8855464099248444571744) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 774704907479523466) (lf 3440993) (lf 8191291210914331230250) (lf 774704907479523466)) (node (lf 11879702699) (lf 125354795368476) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 9150593966940080570422) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 138001461329958) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 981870486713761803) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 105564659515436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 8265105220901695832128) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056403) (lf 7453232278088559411208) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 100060658843659) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412128323) (lf 15704342604) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510338135) (lf 1008923970718318668) (lf 6510338135) (lf 6510338135)) (node (lf 3252619) (lf 7674593209172499939340) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 972878684917268506) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1080980468130512980) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551661581) (lf 8412697176895033917484) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121098343) (lf 1130496974085505032) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433745) (lf 3285391) (lf 7969930285327948841008) (lf 1433745)) (node (lf 11216124835161333678096) (lf 900805692213379100) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 1008916274136809530) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 936845487368699952) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044238822162438) (lf 12885426187) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 32439015923739) (lf 116560447045686) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272265) (lf 8855473088855513284672) (lf 15101272265) (lf 15101272265)) (node (lf 974903) (lf 909828288926007304) (lf 974903) (lf 974903))) (node (node (lf 6375596055) (lf 5100748811) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404162) (lf 131955757547606) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1008928926708908190) (lf 1080990361923141708) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 936853185493598220) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73735) (lf 3391821) (lf 828755801064947750) (lf 73735)) (node (lf 26941055131685) (lf 1080983764853276683) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 900819985864540214) (lf 16040730831) (lf 16040730831)) (node (lf 13355938164705535475786) (lf 138001461116940) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 9731940489) (lf 3449251) (lf 999917876880851032) (lf 9731940489)) (node (lf 3691405331) (lf 8412616103305648078876) (lf 3691405331) (lf 3691405331)) (node (lf 990910679573102740) (lf 1053962166686400570) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 62129722499121) (lf 138003206357080) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1777815) (lf 15435874315) (lf 1777815) (lf 1777815)) (node (lf 105565935550622) (lf 15301640250) (lf 105565935550622) (lf 105565935550622)) (node (lf 121510733439179) (lf 9150539933640156676168) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754200477880) (lf 8781559980984648679432) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1286289) (lf 105562445021248) (lf 1286289) (lf 1286289)) (node (lf 117661570236610) (lf 136354743648356) (lf 117661570236610) (lf 117661570236610)) (node (lf 17248821471) (lf 9150611997831264501844) (lf 17248821471) (lf 17248821471)) (node (lf 3162391) (lf 7453232284685629177876) (lf 3162391) (lf 3162391)))) (node (node (node (lf 614411) (lf 3178841) (lf 7969903258232626429990) (lf 614411)) (node (lf 130303739125901) (lf 1080990363735162982) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 8855337975369133785142) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224444022773874507946) (lf 1130500273828397082) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12013707411) (lf 3473791) (lf 7969930299621600002122) (lf 12013707411)) (node (lf 65424633159703) (lf 9150539909450900865052) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 8412616123096857378880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974965) (lf 7231754255613330292744) (lf 974965) (lf 974965))) (node (node (lf 50031738724379) (lf 954857688331354156) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 13422395464) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 8486529204579442917448) (lf 6510321749) (lf 6510321749)) (node (lf 7986864223) (lf 8191020978444014092300) (lf 7986864223) (lf 7986864223))) (node (node (lf 11208532131) (lf 109956263641099) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1008900880973905964) (lf 14027399365) (lf 14027399365)) (node (lf 15369789603) (lf 8855491115348650704982) (lf 15369789603) (lf 15369789603)) (node (lf 3227941) (lf 7231871356900223533078) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 7453250302382673575962) (lf 1597573)) (node (lf 1368103) (lf 131950724382796) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212746) (lf 1026915279751970860) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 129757741613220) (lf 9150666047623862812768) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 385041) (lf 3424613) (lf 909828291610361904) (lf 385041)) (node (lf 11745452199) (lf 136349911810076) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 9150639002936354357302) (lf 6107619411) (lf 6107619411)) (node (lf 7584211051) (lf 1130500274902138922) (lf 7584211051) (lf 7584211051))) (node (node (lf 14295474325) (lf 1026906483658555403) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 117659287601196) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509769) (lf 8412697187890150195264) (lf 123709622509769) (lf 123709622509769)) (node (lf 1728691) (lf 7231889363602151653384) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663780156267462668) (lf 981884780365135883) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042086981) (lf 119860995244116) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087631) (lf 1080983764853276748) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 7674755346455666966554) (lf 2483200005)) (node (lf 58827831894059) (lf 1008923973604081750) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114897932) (lf 8634085127377715462188) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584129097) (lf 1130514566271811592) (lf 7584129097) (lf 7584129097))) (node (node (lf 1695883) (lf 3457393) (lf 111063426596938) (lf 1695883)) (node (lf 106114751766673) (lf 1116978477548388380) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632852) (lf 116553870311482) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 12752191605) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12282224791) (lf 1138764) (lf 12282224791) (lf 12282224791)) (node (lf 11584825526706189451290) (lf 125356540198966) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1794139) (lf 954873077803089992) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 882809989696618504) (lf 16712130775) (lf 16712130775))) (node (node (lf 1826975) (lf 117657073008698) (lf 1826975) (lf 1826975)) (node (lf 1026937276495052932) (lf 126458467762266) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 53332690051161) (lf 8265105231896812109908) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326221) (lf 7674728317161321299980) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188959098322862084) (lf 3178833) (lf 104465954029606) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 1026943869671735392) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827023) (lf 7896071254737473241142) (lf 1827023) (lf 1827023)) (node (lf 13355938164155175485482) (lf 1130488178931875862) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187977) (lf 3219847) (lf 972885284402954308) (lf 1187977)) (node (lf 12282388643) (lf 954848888547278876) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856315822162) (lf 1035953265466703930) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132507192107185) (lf 999910175803162698) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1515669) (lf 16107266160) (lf 1515669) (lf 1515669)) (node (lf 1581121) (lf 16643981370) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 8634040106774604464200) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056427) (lf 5534689831825006821388) (lf 2056427) (lf 2056427))) (node (node (lf 15100780689) (lf 963875882702389312) (lf 15100780689) (lf 15100780689)) (node (lf 126458200178882) (lf 131957099724906) (lf 126458200178882) (lf 126458200178882)) (node (lf 17248821465) (lf 8412697199984778100822) (lf 17248821465) (lf 17248821465)) (node (lf 3293463) (lf 909828289731313684) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1663115) (lf 3391835) (lf 7453277332776530870314) (lf 1663115)) (node (lf 792728653582860428) (lf 1117021359777448042) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353743) (lf 1116992771199696950) (lf 132506252353743) (lf 132506252353743)) (node (lf 7315742797) (lf 1130514567479771162) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161207443) (lf 10470121500) (lf 8781650092559614853200) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 8265123215508996046876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 1008911876090331200) (lf 66526426882133) (lf 66526426882133)) (node (lf 974947) (lf 828743704423596040) (lf 974947) (lf 974947))) (node (node (lf 85232590957989897410068490) (lf 1008900880973791243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11880144581317376901187) (lf 123158724870216) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 6241820701) (lf 8855491107652069310536) (lf 6241820701) (lf 6241820701)) (node (lf 17249018097) (lf 6125012663782550487052) (lf 17249018097) (lf 17249018097))) (node (node (lf 11476983971) (lf 1026930672914726923) (lf 11476983971) (lf 11476983971)) (node (lf 14027399305) (lf 7379562415175108132908) (lf 14027399305) (lf 14027399305)) (node (lf 15772442819) (lf 8855446081551400173658) (lf 15772442819) (lf 15772442819)) (node (lf 3260711) (lf 855780696290361366) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p35714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x491602d923ca473117c91c4e3f9d3238fc91e80d122ed48ee228923aa4871f14058523f838e33a41ac835d06be0bcc15b88170f1e1f043fc80b1044a48fa920c7f9247948fe0bd8e70a47b07cc111523b80f21d843af841ea4731d848ef5235804e094a913c2a104a5397e1798e5f06a9477e27985ba9cbf0dac7574e538ec21d7c225917b1d6933a603d91de801301d412d80cd00110ad6674920b23ce397c75092271d9a33a472f920b054a06f41ac835d061e0ad47294c3997be08f45ae400380be000c099481d903a02c215ace67246a06cc02c80cd04b60d7c1498075247230e4063844101621f043c78817056a1b442298ec698731dac3b487610172039c0f486f11d8e16dc3688ecb1872165462052398ebe01fc4c586531d8948d638c8e792406068c175522d91be2062913ce5f1d5d489603f921388a2031a72fc2a523f533a6152922703ee48b40de8ce88f371e6c0584d39919e1f6a69bc75f1a721a9469b4e458fb638d646787c48f371e6c3e34ce9854a036403c92251d9a0d641ae80c706be0c3c90a923504aa33a240ec7c9056a1e7e3cf881c99d31dac3b487610ebe38d491892331c8244f422d86f11c8a06cc7368e6b0da2194c674817b1c1939163af8e831cfe1b443298bde9c83390474381b71cbd39060d981b51cdd38d675792370882002406a8e3508a63a9a71ac0d10ec21d7c9098e351c8211447228e3f1cc7194c5e04009851e1d843af82af23ba205c00480590f1e398c402917b0482194c735523780e601d473a4e4181aa034472052358e32475c17552339cee06cc73252319cea06cc73151d780f206ac8eb522b91ba1f5a913d227054a1c64915822ea3b302c48ec87a8a45f0a94916c305045d489e38c922724570c1417452298ebe2ca43528b26a44f00743b582a500f2489414091d1012948963af81ff04a5488e1fb83baa4430da41828354a43f0bcc1af92108f371e6c3ee8132a43b0a3402d80b123ba1f141af879706aa1ff490dc2f3044148660d98132a42f0a9418c5215834a480a909c71902ba0baa908c2af22ea0882907c8dd0ff1483646f87e4a4171dac3af8283050e01f415081f904a5482646f87c2a40f06f414d920586da0d62901c761240301ec0c551ff816a0b1a8fec78f0f52017a8fdc1bd23f30dac1ac51f78386471a8fac7dd116e1ffa8f9c13300be47c63eb88dd0f5147be46f87ce9d9b47bc1958ecca3df0d541908ecca3cf1d7c03e91e6a3db23cc8f5c8e5115547a640080b10f3e1f228efc76123bd479e150824ea3cb0dac1aa51e38f721e5c3e88108a3c307cc11051df81f6063a8eec2af23b702c440b91d991ba1f028ebc04b012147563b0875f0892474e8bd8ee2a3a302d405b835ca39f0a948e6c1f7045d22fe19187568f471e8c45f51cb809201b2201c049080547263b68717075e133a8e3c761238b01ec0c7435788be16ea1aac35701820d528e1c75f05521b14412c0c306b11e963d288248407146c3ac42018402080c39051c1906a0d928dfc143063146f60bb819aa3771cac3be5193a326209a8cfc2d905d517263b385c9233e238a8dcc74106461d628dbc83d06c946d63bf8754a367459c01647a78f4e20d28d8c1f9009a08728d7c7370ef946b6251919aa3570d9417e91a9906a207e478881ea34f03142dc51a5865e0baa8d1c5c52343219c8cfc8e511294676251851d2337163408f84d0a3330cac09282ea8e9f1c8c3a751978e7e149c3c1832d0eb1231e463870a90d3235c4345195910a226c417487d91e221f28c9c8f111a1464607282c68f431e8441182fc90df23c4437518f858a0af4063518d8542092a8c5c52b0f021d5245ec8ef11e222f28c4c5c50927235446b88968913122405c8492a30f185c8c2c773099d460e39b82faa3031c9c27e8497097945fe00d8029077145f627984ed020917861c485e0a2f701fc22c8389084545e63c0875ca2ef0acc8bac7f922e7237440b41c988be072427985b2a2e30f643a183d6a2df22dc3ee516d837e16da8b5c0bf005945a63b3889f11ae239a8b3c1fb03fa1c828b2c74308b20f628b1c45907ad458637586f522bf0a748aec463018d456e387871b09ed456622a9157837e16ca8aac7830eb9454e39e875a9c8b14fc89e8e449113237444451518a6a1d728a7c45509214536167914b818207aa8a4c0e100d9451e0889145841e00b28a1c29d0d85178603f84590835174e2f085db0ee917362e985cd0ee9391671f85451c89450627b8743227d44ee03f8383227544fe22983f70b6b0e041ec45b18b6a030c2d8440381c6100c036513d837e175422a85b6a277114420d513988a60ffc1eb5137895a12bc38f913305d144d63b3836311c6239441b51338436084c01651318ae6102433f85490ece21f4897c8f111c144b6151824ea25707fc12551298cfe102432d489d91ca2272134c269224f1d9c40988c111d144962b984090a9d448e2b7854aa2431dec88fc8d1223b23c4477511b8f020ca488cc5390eb1374608181889b8b37146e884ff1bd5371628185091b89445e39187310e9d445625384a90059444e889868117bd444e10b8b2aa2230b54887c343067144362b785932217127c2a451098d0a15e421c5107a20e140c2828cf4a20f33c42868d16a20b346c695850119f5440e156868704d1440623784731b55) (ReplayFast.packedGroup 6 0x194c20852eb85e608ba974cecd1db54b9626c80f102694b769108ecaa49b49ac43051fd8f8202c28f4d23b1da5477696e8ea280231d7c0085173a3fa1f023f5c7610ebe112496b47df9db60a5474b4361a2f63b8217bc2f50f82188446e87a905ed00260dd800885eb47a411140098012030492e8e68801306e49778e7b25d204b406081bf25d60bd476080090ec21d7c8bd8ed30a8a2da2004c1b91cf601cc8b981b1016a030405d80570ebe073c1b88eb301a20a341b08edb089a477412a824f1d46002412b8e57249a3a2a1b0c28d018603043af86c50d821884363822322ea0ada17ac12d037203040df82f524ba39ea17ac0c1025a4bac97480c301761d8438c870d0ebe4bbc18e82f5051a0a4414a8eb31d463b6c12992cd0d8200ac72b86e508463b54769842b0a8a2e3a17bc3d907c2018a17ac7df05ee0bd48b980f100ae1fac1118801111e4bb476984490a8a0d823f5c0c301821d7c31086c50c463b6a1b0ce3100e606c402b87c90f3a1fac058817d01a206441a592e506c2005c41b837b06fa231647288c50e151f7e8b981b100ae4bc43ef8220a5e3030c06080bb0ec21d7c1468291052a3acc7518edb04a64b34360802b1cae1b942118ed51da610ac59a52ef825a030492e47df9002223c3ef92bca5db1d843af917aa5d7497476c52e9825a030492e8e96a5bf015c96f481ba4d6206a973d1d900cd4b9605a80bb005e00c40498e56a2e7030405d875f03da07cc8b952e387020f5a970c05700cd4b7e01a805ea5bb0a2c75952db86420c5a96cc0c301821d7c22580111dd949fe02b927ea5af45ec76952d58ca63a8a8f9c75f1db6004631586c48007015c001888f10020884008800523e5000e02b87b10fbe000a8eac44d23a938d671a8224a5070a6c94152d39a721f9a968c88f101949261839248a59f0a743624849919e2122966c0790ebe09cc12752cb8f8602c2964c29d0dd54b1e3e78108a58b01f495052c381b60b1a917c1f7245d4b0602b80cb010e018495fd26b0f714af60788132a57715bc24f85930a954ae60e192b785360d6295ac32105d54ace1a18362a5431d7c95052b1836e46ec19d92af91e620a64728828901722dc40552ad863e0c5a955c86310661efa954c0db04f20b1a953c07901b609e492652a5a40e39da951c8d510714a860ff829f04a54a7e447879ca53b0a64117529b8ece234c47288e2a52f1b94360528b85324732249c4930b8d49261b48354a3ef1c648fb51c186560ba269ac8f310ff239443f4b719a7220220c5c75f16b6062c5b883431a6a2d0c413d229104e23c48e04d358ebe2d6c0c58b7106864a5c09687190e1a34d492483169a6b1d7c69a81b916b6062c5b88343252e04b438c870d06b20a9418c924986ca20dc4728829251534d60c58e7b240e06f41aa83591cee0bcc14482a1054a0aa47388ecd1a6a49220c5c18b1cf60dac73c418b8ec21d7c4ae81b903b2062a46ac8d711a94a5e94b9292a5331f240585297a4e24a5673d8ce91cd14a4e733929199d239e2947c875113623e2433c8e510cd4a3608e82eaa5171d7c5ad922906422d0a8b9c2531d4520164029173055d492602d8e75246e07cc92491e0a5130da473c47a786c61e9c41352878e6a165c3be52859da6112c76d51c780f61d7c8e3528383860d728e3c251049e009c06091c6a50307b4128527f87da00dc0314ce9838233a291fc07b0ec200c40198e571cba03d40d4818ca4530b5419d51d781b2475a477c8f111de46ea3e7c7cf11be1eaa40ec2ab0e2a1c3440e8ecd056a18bc91451f7a43a0baa495ce750ca639fa40ed1e7037a1c3438c82a906ba49c440e831919d248dc93b835906be1d843af8b15164224bc49591f70d8a1b0406386210d8e03240ee81e9247e2a0c2db859f02ee3a1a8fbc44108ba115c23185a123ba03547738edd0a8a3a0a2d0c17b0b423a1a40ec2a9037a0d7493891e70ebe0c3c31586bf0d8a08c4363844108ae118c01391f7246e39041ae830f06b20d7c73380591d423b1c14580d5103949f63b087690ed61d7c89e846324f71bd4360527988ae031a93bc28b051a3a3a93ac4630b6d487607a91f6a2ef0aa4146805b0ebe07cc90e84410d8a1b0431086c722ee48f2904c24101624824403527391ba2012938c32123c91e5e3b0875f22f63a923c7c05b051e02c43e287970ffa1f043c78817247a4784179835506be1a8415b526f80fa0a843af824f04a609540f6921ca4db233c3fe526b919e1eb292fc05b24bd49a602c80b11c8a04e2933c8f1104d4996061835ca4c71d843af8d3780fe107a69ac76b0ed21d7c38a870d0dda18bc69a82ad24c534d63af8d350d4234da916c807245a0aca931c6231c51498626d8de0a4bf00cc02f525d8e321c340de91fb06320d7292dc8df0f6d49668ed82b2a25f0bcc8f048c38e161d9c89788c2a4af1f0440280b102f6090a92ad2510ef9494e39191bb24a31d9c89788eea49f48e4773524d809a0242726c0771c9a016c0e392391d5606d492680b123ba1f141af879706aa1ff41798224a49b071c91c8eab0a8a06d403b805b0f2602c4726c0d102a638da3c9c25500ee016c3e187c50f261e5c3f288510ffa089411182f3002200548e8835d02fa102c05e8191010a025c726524b80ea016c0f9923d249309043fd924791be201a71ace350ff9)) (q (ReplayFast.packedGroup 6 0x38d40584ea985224782003c7610ebe001c76a8ea9088249849424ea9800e3aa496e8ed89d53001c76a80e91c623a5c0bd80730012015c3b0875f036a3aa493087df25d202c43e188df0fca201c428917b1da649ec06382971d4607cc329841119ae0904207801306f60df419b83350eee1a340be8581118549ee3b0875f00fa4b5452a52618ebe0a7494b4ea9800e27e62298ed4800f001c7548441088e110c4fc91d29d53001c039800900ae1d8422f85bb13f213643ef92e49ccb237c428436180fa0a5c063400782f601cc02b87610ebe001c1b08ed91d2e06d48bd8ed31d521f7c97480b10f821f0c3e288dd11be233c3d488510fb639b41bb80131cca0f841f883d71dae136427581351cd13aa6004875f053a1b043628ea90c423a8c1f9829123d10d863b0875f088a110c1b051e980ae02c43e088dd0f52018c00282f49d531d7c03e824f055f0b0c063400782f601cc02b87610ebe02fc06284411db238c40da917b08c23b4c3ef92e901621f043e188dd11be1ed43f2880710a239b40038013002a0dec1be817f02fa0d1c1578ea3066e194c120840f0eee1a3421388c2855f1d7c157824f1cae0954215808a9cdb10442058ea308560abc72b4e6580ae4bd20d8ce57055e3a8a0bdc1b102f6034406992dd240e47a272fc455018d05ee0d88e6502f6397c152927d056905ee0bd92d9036139960bd8761036216447328ea924c244f403980090ec21d7c74d8eb91cda45ec0d98edd08961e3c9378ea6a4c33aa43b081b1001249842dd87190e1a0a6c1ac835d06d246fa754ce650d361d843af928525f139960bd81b124c24ba496c8e5f25ce39863b0913c9cbf06c496e817ba4c205ec8b992e9088e397c15a8eb3051e4bba72fc17b0532481c930817b22e64ba422391f325dd05ee23287610362002493085b70b7a16ec26c87690ed649ec974844725f2481c37892372472139492e82a11cbe1b44730817b16b93986368844700e6015c05887c10f8a2374467885f0fb611ec73083f10f1e3aa272fc07302e248cc73280f11cbe49a297cc7df25df06c43b0800924c216ec26c807300ae4b9691c8e6901e206cc722c0b11c8a04d293dc46524c206c43b4876b0ebe27e4972828924f54b960d8926113f211943b0875f25ce4b948bd84431da54b9e3b4876b0ebe0aa493d52e583621d8400492610b7601cc02b923909ca39a476b81b307e24b9a4fcc761001216ec3af829d22f639bc3628079079a481c72b8ed308560fcc4fc52dd8ec244f476a52d98ec244f49038ed4a59b1d843af842380fe108a930c45f0361493e5ed86a517bd48de14782951d2147ee14c80c6a3d31d8489e8eb8a3ab0a9c93d517587ce11da8b9c2a7002139b69278e6c9ddb015c31082f49dc316f423d48ab9156239474ec8f30ef1398600480570ec248e422f8e6125ca16ea737c45f0b43039406342f78ed21dac3af82a30d82107c37a41b18ec21d7c8bd82f70362034475d92071db10abe14b92cc836306c417b8eed1dc2112c76c82af1d56194c2d08e9d25ba0ad22d0c1b105ee3bb41578eab00e605c43af8e6f1d761e3c2d08b5a9cdf002414d8e6f06b10abe00480570ebe01f495082a123ce3a74129835d06b2095414a81ed05e60d7c11087f911ba205c15792071d753b8e05c82ce9db701fc22880e9018d0bde3af876122f60bda746c605043939ae018808a85ef15140d891d5036a01cc77182f71cd63a9476982a50536392c8ba4e6b85ee15147464e4b81a2392a17bc1b10a8a3b8c17b8ea5052647540da807300ae39ac05880d11d6a481c7694e6b8362151477182f71d4a0a4c0da800900ae1f1446787db0ffa3b4c1ae82f322e639ac74c42f78362151477191d5036a01cc8f48edb05ed47a606880cb1d6a4b3472c51759d321e3c75a4e8d85423b4a17bc0570ebe01f495082531d3200ac0f681f9052a3a34058803505ed45ce02b91e09db702fc0d885451dc647540da807300ae1d7c95082531d3207e414a8e8d016200d48b94ecba4d62022762c45d24c53a2615b917523c139be1b48eca9cd70c3c95e8e6a9ca303440658e509c97481c75a441f8ed61d7c03e824f04a6031c0fc841e836306c472582a91db1392e76c91fb1d9506c63b0875f0362151476982a923f63b1220fc0dd050d06c603f845d083d00263af80c1018606e40d880d10196034c0048e771c963a0c91d92971d1100260de81bf1db248dc06080c3001200447379263037e06f40dd87610e1a1d7c38b8e691db63b4c32991e909ee498476b51e9837a030c0d880d323d23b5291bc009037a4bda8f4c0b507fa17742454e6f837e06f40d880d301963b6476a8e570a8a47a20d8c009018603043b0875f036245ec0088e88836306e400492c5246e06c406180c100ae39bc0dd81bd037e47cc96c80b10f86237c3f2880710a2004497c875f0ec245ec7518edb1cd203c40bf8347066e38c476c8ed30ca61044207801506f60df42c0877725de090297cc17d01e239a2942d17b25094bd600380608f971f2c0584e6f837a06fc97a4e6b9cde151473551f3a5ee0a4c8f94ead8f2e112c75652f7a58a3a8a96cc0c301821d843af801123aa4b641b051d38ec21d7c8e952f58ec21d7c76c917b0a8a3b4a979cea305263b6a978c05702694bbe34688c29d13002496281b91257062c4958e888823) (q (ReplayFast.packedGroup 6 0x10a40db8ed90f27118c89e8e0a8853015c21480b08eef11048b9442980ae1f1446787db25d604ca213c077000e4a5473d876100f600240c780f51cba480c0c8801106fa48fc92f87ab11be1edc21381b71db24b7490a8e5708560222213c0111d66001c94a8e7b0ec201ec004818f01ea39741be925f0f5223743eb87c1051a01dc0758057016204d4220844909b216ec76c441f9d6a3a7c3298ebc8823120437a437d80124854728437b8ec201ec004818f01ea396c92f8e8e82f710245be4011800e062c3b0875f02f64ba4008865325ad004600882971d4506c6003892a82f7001c004829d1cf601ec23085a08023001c00487610ebe39ec751807b0021005600380090ec21d7c73f8ea5002348d40c7400780121d843af817b000e032406880d3002200547288eb900f248ec725805d1d9a114c2148e631d3d01761549278802b481c008c01502f6001c06580d300223b543b0875f1cae4ba491d8e631da5005600380d11d66001c06581b08023001c068801108ae49847594011800e034c76a400782f600240038011088202bc20f80151d9a0ad41bd8411085201747564015883e0044220817b00121d8415487c900290bde02b8e88802b001c2138011083e00543af8441015a05ec03987611d72382c74d917716a608f45e040158882002400a82f706fa3b1475284491cc23aaa20fc011083e1d843af9284883f0044220917319ae107c00880ad015e110400480570ec21fac74b8ed90b7613cc26c8e6901e24bc43eb87dd11ba22dc3d487ff00be48f401b86211119107e00887610ebe39bc94244118022109c3b0875f1dd2112c8bd8edc86f7394c75e42f788820bda00aceb91d3e0a8c20f4011800e05ec3bb801500223b3415a837b0822017602b805d0ec21d7c5a98bc10d4a08f4329869f22f638fa208c007002a004415a837b1d9a1ddc213817b00e605c400480570ec21d7c1be841108523a3c5e086a50d3e1e5c726923101621e4c92c4411802a109c3bb845306fb3a9c150841080230054213800702f600243b082a900220df422b87c992961f1e07380c686fb399c74d40118eee00441458009002a0aa41ae82f306b20d7c213807300ae1d7c8f088010ff2223c46e87c9102e02c415b81b50d8e0df43604011802a0aa43bb84270822115c00887770012001c21380150552104422b84290ebe1b143108ec51d4a0d74179807302e2015c7478e6124ee38d47268e40882300241ae82f306b20d7c02b875f1d4e01f495091e704a63a6c12a81ed051a484200ac777084e001c0bd807300ae1d843af8e6d0f8e4b148ee80b10f86237c3f2880710a21f7c4fc8ed525d245ec769927b0ca61044009801502fa09040c8825504b6395c06e809693f34bdc3e347df884e1f1c76a845722e51f1e2138e6d02f601cc02b87610ebe38c43ef80b10f861f1446f88cf10a21ff43e38ed51d2e4ba48bd8ed3247a10443108379111b44fc76747c7884e39b403980571c621f7c05887c7116e22343e088dd0f52001c0bd80091daa27e4751841f016e3a2c89f8ecf006e018c1f083eb07ba3b5c24584d909ca16f42d18ed89d171c54386862e9cdf1184003800905ee3a8a736d2dd24f9335e2138ed48eef001c66b92711d5d10a6150841e884f001c3b0875f08ca109c22084470886474c97392d6884f1194003817b0ec21da43b58e6d0de2109c76684290da22f0a214c0071cda109c15a8ecd06f601cc0b8800900ae3a4421480b1036a48cc91c8eba8853002402b875f0f8a233c3fe84291d3e01f4150825306ba07b490d44298ebe1d848bd8eb502f6398a213c465000e1da43b58e6d0de205ec66b8e8b1cde00243b084271cda1f7c66b8465000e1da43b586f102f601cc02b875f25d23a5c3bb86d1085201f4310925905ea09549404e6f99ae119400387690ed639b4378817b1cde3a2e96287778ec21d7c9748ea30da245ec3bb4e6f88be49f43af876102f639b423280070ed21dac3788cd722f61f7c06280bf00e6015c9748ed30da2383492c865304aa093c7514e6d88ca39b4003846125cd39b623280071c62399e2308e0a9c6300243b084611c62109e0d984269c63335c230800700e6002402b875f1d2e0bdc1468ea303e63bb436286bd017a02dc363925904aa096c12b8e571d16013404a44298da210a2705c7690ed61d7c8ea4cd7800e3aca3bbced30ca63832214c7610ebe38343528e0a86f71f7c91b8ecc800f05ec00487610ebe001c14c837b088210a400892e908961ddc07480c70d4e29523bbd2631db910a62208447088645cc8e9437ba40e0dec003829902f600244fc80111daa4ba40748edb0852031a1bec46308ae3b9a1bdc0090ec20df41bd81b3240e109e93e91df1cd10dee1bd800700120a641ae830f05e648841be92c5084e45cc974437b86fa001c14c817b00121d843af837b22e64ba476c917b1cde10a693d8ed286f701cc02b837d000e0a648f980b10f86237c42892c502f61d843af84291c623a8c974917b06f63b4a214c37d22e6001a1bed20706f9109e03980571d420a4c05887c5119e1f6c95e8e6686fb0df422f927c86fb001c962846125e605ec03980570ec21d7c05887c311be21447188ea325d245ec22f8ed31db20dee3298e6d19ae103c1bd837d066e0cd43bb84270852230a93ec1b51db1001e90380069c6b) (ReplayFast.packedGroup 6 0x9020bec07302f905fe039817e810f01c4043440d80ee1032113c05b044d088e02d8222844b016c112413980b204e209ac059026904de02c813682670164099440b80ee102a207c077081d02260388088917711c488444c38e4e130a260c727098112fe39384be848701d412144bd8e4e12f245cc349220522de46b88c690e7235c439482391ae208a44fc8d7113d22d647288cc90af239442b481191ca20423f7c8e50fdd1e5646787948fef233c3fb47d1919e1f4244dc8dd23f91e3646e878c909f237445a484191ba213a41fc841107d20c64208830902b210440a47f590821fd244cc89b1131221644d888490eb226c43a486d913621b242dc89b10b51fce44d87f2889f2304227437f91820dfa457c8c1115d216646088589143230445048a991e222a2419c8331175229e41988a6912320cc448487b906621ea431c83310c52136419884c911f223c45c48a5911e229243cc8b710f11e4646f8790908f237c423476791da1d9a470c8eb0ecd23364718766919723843b348c991d21d9a42ec8e70ecd1c2e466870a9087232c385479d91921c2a227c85d089d0dfe421837e802f1e7400b47998f32005a3cac795002d1e463c880168f1b1e3400b49f980b63aa2495c0f100b24862101c73f0405223603e918c883701fc20d409980f2026204ac0790129107603f841c884301fc21046718ebe19c2129c07d04a5092e03e824a849b01f4126424f80fa093a428c07d2255094603e82508acb1d842b246758ebe19d22b3c7610acd15a63b085688ac71d842b1409380f2024a048c0790121025e03c80968ce71d7c33946778ebe19da337c75f0cdd204e03d8dd0831301ec0c4418780f6061a0c6c07b031915ae3b0856a901b1cf48da480b8712458a403c047229120160038e429003001c71c47fd800e38da3f5c0071c65018e3f580628ff3201412047eb82aa42fa3f1c0d1006603bc3f147ad9012233c3d687da8fd33c040c98ef88fcb17fc01647e3a58e497a3efc8c110251f7617390128fb7034492f47d78e7e1d52031c7c500c51f2602180d7002b01e400a47c582d242fa3e1c25523ad11a60b49082816305a481940678baa4562031c06320da428c81d90871e82402485f87c5036603440f98073051a016c03380f1036603440f98073051a016c019925f0f5223743c687d724ae005c09a844106ee13643e940679fca1f2492582410c42202440388cf11be1eb43e1881900be019c05882b3006e11a23e4c2570f911f4e02d87d307be1ea431088dd24811f4e02f8067006e0f8497190dc8f8b03c40d980d103e601cc14687c50482202446787ad24be4b7c7f287c985ce414a3e2c0d901a201cc03c825504ae475c8298fe5009a497c04887a9032223743f1817c8f83064408445df8bb2177c3ba47b782be3f5a1cac1bf0b75018e83690a32076421c7a090091f6a016c146807303e603440d980f10062096c120924b1012201c4068621119e237c44787950f5a1f0c40c87bd002e018c05882b301160e54234c46921ba44fc87047978b6e16e425585688f27202c3f4478f8ee20dd23bbd20703d91a9e3da842991ba1f8a0f6c1ed1d81109e00b929f100107b600381ec883f00a41df437d800e38ea1bdc1bb018d0c3e09d8104847f07dc10e423b80fa44b20f6c1691c7906c615186c4831f011c036401584aa0252008c0e908a6031a004c0e91cbd001e00892070012001c11d8010801300440038009054a0d7418291f70022001c00482a506ba0c3c96280150ec239040d892070f25001e3af876122f6004400487610ebe07b403d818f004e489c0f68009084e0044003818b047e3b3420f9215241620741bd865304b639621bdc76100f600240c780eb24060644008921d002a027472d837b00664b1a17bc8b70fa508fe0088ce9055249720f6c427002a02740558011000e002402b875f1ce239dc11f807d23ce0a84129825506b20d740f6921e847f001c00a809d01560044004875f036239d4154835906ba0d7c17982f70d8e1184360423b9d8a0ad200ad2ed00220054353920706f90056008842900120a941ac92c5002a08ec0ec9202847700440048359000e062c3af81b11cea0a2c11f823b1cee1184360918f058225aa00ac01108520024152835900ae1d843bb807b2406063c07581dd018e11043c780b100ea01dc00a478f80220024152835d05e6015c3e288cf0fb604cc0088009054a0d74182800725251dde008842900120a941ae8305000e39e2214c0110e321c3421486a719d20df495c928306d20c62353c0d10022001c9524429802210a414486a719d24972353c01100120a241ac80071ce20a349448e7688531ddc0088007031610a43538ecc88531ddc220842900f6002400884270552031c07392e68eef10a4008877705421e3c03a80771d491e3e003818b084e0044214877705420aa420f8ecd00ae02c43e088dd0f520dec329878f1d311dde674925d002110a621380071cee39fc73884290892110c7438e611d0510a60038e7f00ee00440048057016249bc3e281b11cea233c15487fd225e0d72213c011000e002438c870d05360d641ae836925220c62008c00700121d843af8e7b00f6063c014801108423b4a008c007252a39ec3b0807b0012063c075802700220df40c58077084e3a5c9628ea323ba194c97482a70eee)))) (q (q (ReplayFast.packedGroup 6 0x71c02e401580c60054841431186220c34390479d851a188c36786ac86ff0dfc3ce4e61855245723f1c5f30ce9057e3478674802b018c00a903280cf117c1eb406380c6019c0af47c5885205f20afd0291f4a05a479687b702be3f6a3dbc19301de00c406587c484b310c4044406780ce0a340318259203e3e240f9825b019a0904404926b02d23c34018805e84b3018c00a8f9f02d23c84066825902aa3ff212cc03100be1eac8f780f10fc6064c0844067a02e1edc82c406380c605a4033905d04b23cb2719c45307ad0966814907f02aa057c8008fdb00660962113c13523ea089a12cc0730366096406c81bd052201e471980650f52483c73092449c6703641f083f521621774475c4530915096606c829100b601e485780d311d6096403048eba15e0fc40b690b084b31ea4731889a80cf05a4031825920b23c8403387e382be3f62033c8eb21220374019901f01de0344039828d00b606f41b581551ffa06cc71b87db05e61ea49158429113604d426c8e33212a113484985d500ce1f8c0f54e59816e02d41ac48eb81a2407c039828d00b601e406c8e5902aa3ff40d988ea84b3018c12c80b7016a47e2733c381077138c601583ba84b3399c0b4801504b11f768b3821c84b33c3412c8fd11c621f7212cc1f3051600cc3ed8e310f521eac809920f24e647bc0268221248a0904121873904aa096416a8091067606444158109104603b417e4e678f6e405a731c4451cc6072c8594e638882111c06382a9216939863118e5d216939662228e590396424a72cc441088e031c15490949caf12ec0854e3f826a4b4c0be4e3587020f7a6e8c1bd06a523060af8fae903307cc90782b18442005e1798352802b005400b80d10f6e07cc14582b102be3ebc3f4c25b006238fa158c015002e1edc3f480d103e6016c145807502aa05b4158825b1ee23df407780330fb606cc3fdc7a9113648ac907878d088204d492283770f590ac60f9828b11820904310880924d60ac23f4c1f305163ebc7ef825b0fb63b2c12047e38a7e06440be47c9866e230a00ac0170f6e005403147c1a4d60182105c4610b690056105804d002a1a8e0d580d90125005600a820b009a036435147bd81a20fc471a46a383e60a2c7ef80ef0fb600cc3d487ab24e647bc12082550f82024200ac20b009a03640f9828b06d6057c0aa816d0d461fec923801504811a8e06c81bd01a207cc02d828b00ea088492282f30c420ac43d487ab24e647bc120825501220d4c0c882a90d4603bc01981088d4710a49158fcf1fde06cc078889b026a05f4223844d09b214fc7f480671fd90ac606887db25c21a8c7f583f1227e3fa2105ce3120a238c406c80d100b60a2c03a815f02aa0ac41058fd31fe6064412a80ef0fb606cc04887a91136007c915920f088204d492287ad89b218841ef46a381a21f6c02f80371fcd0ac610582570fc63f4a105c0d103e60a2c72082410f5a3f4a00bc017019a082c77c80cd02d23eba105c01701921edc158820b009a005403187b7056203547a8809d019207cc14588c1048218844048d391e6e06f41b5815f1e0203bc0aa816d1e123d4c09a84d909b63d542ea845500ce07ac1ef85871ba1082e0f9820b1cae3c02105c28b1e22095c1058240889f114c1ef42b18f92018c0de807901921edc0f9828b11820904404924724da206411082f302d2113c158835f0c4638cc86841958d260a0200bc7b70d4607cc02d828b00ea065477c825b11820904310880925a234e43de87e9029a3c240d980f1026a4a6426c844107be0ddc1c08017007a3d223f4cef90fd2396478047f9907e1d9a0cac15d02d207cc0a9816b1f5e096c3fb81f300b60a2c03a8241032a1fe272ec2a91cb7118406341959012491c9688d390f7a3f7c7d781951cb300e40434e5782be3cda3fbc28b245a0902365c68311691a8e3db80630d963cdc06c86a304aa095c788804d01291a8e1b581bd03e6016c145807511820904404924725a249b440c822105660bcc0aa8f0903664a643518e331ead082e40487f704151b2e3e486ca9ca745a4309483b80861b5e06c80948d97018c3db81f3051609049238819056605a406c81bd00f2113a105c03f0415113e36c86cf219a0174868419586960a2c03a83651d863f7c80190cf106e20ec0778195036604d445a92cb09b61b2c36b844e9ca31f340844e4da3c6021a725d26b25c1390e06e80949c8307c401a8e3f84823b2c02f47b78f6e3e5412d80cd1c163c5c018906302aa057c0b68ff91fae41dc0d980f10326021c46b87b90fa234e408584fd026938f6179830712563fe271dc7671c7320fc1b24387870e0e143904e3780be47c449547b78f6e418a71ac6d1088e11e2719c2a906b51ede7058f1701a238c43db904b009a03647198191012538ce01980ef0f8938c6145803504ae07c412088090fee082a705c16920c53746258856899d31dfc3ae4cd78fee2022478c8e111321712476c0e7091523ae8ec87da91d3216c47047c5a58e017a18dc7c51e810c4e18987130635239e0af90628ff30a2c3fc42f580b60bd2472c1b32561238e8b284f691bf04848a348dd81a645d246bc0712581233e072914c919b441c88248c780e239aa460c2912495017e02b805e80cb015c032406180ae0182309c7250c25088602d8220811701c4045424180ea) (ReplayFast.packedGroup 6 0x4166197928ca0a71e0c196875ca0a316243ba504f8b123a3a825c589099d40a63a0877f0ead407e2558564a02f03d40c350138d3e1dea804c71323493f0e3448fc2a007133c38d8616a00312942674ffd8a563f3a7fcc34306793fce34787749fdf114406e848e9fdb0e241ec4feb8efe1dd27f3cfd709853f9634a86f487833bb421e43b7876e007c1e04fdf809e3f6e1c183b89fb31c7430e4fd790da23827e9c7810ee93f4647c877c9f9f161425284d09d4f19f47534fc3873e10f27dec59d0aa1196e33d865a9f4f085c1774fa586560bc27cac69b0ef13df610b86189eaf1d1c18b4f55875e3d2625184d29e830ebc26b4f2d919222bc32e43858e36186430b8055070a0ee2790c4a309a13c5e16c82ec9e231d1c0a183169e1b16442b2465b8d3e196a784c7850ee93c062f9866e9df317d430b4eed91522152774c7470286147427b4ee7875e461a76ec5950a993b6e4368ed991b21d3a76bc869097d3b56395874e9da70a841ac4ed18f0e1dd2767c8d5097e1c043a74ecd88e23b2e342843a9d8b17dc2fa802c9d4715ec7514ec39152232a760c4a50ac50abe15d82ae9cc315c47304ebda5460d9275dc2091d7304a41774eb5855a09aa759c7df10593abe16086f49d5b22142a74eab8be61862754c1f904993a9603b80711d493a9e03b80751d213a96238843a9d4701cc0388ea18696067274fd2bb1d37220474cc8d50e9d3a5e22a8487018d3a462f4865c9d1f1e243ba4e8b85aa0d02730c4990a9d397e03c80d9018d39061c083f907ad38f602780929c6f06dc7ff47fb81a6032c0688fa683bf117c0dc84ed0ff615740ef85b2925706fc0738e5e91cf00dc06883ed00c123062fc866e903316b425585629027070407d81868ff7157440947f78202061a3f4d15522f207aa3f2c0d1052207cc3f447e38956160c2d285628fa703d40dc81a3030d1ede10e82db05d5019e1c084f300cd1eb6067803d0862022a385c6910fc51a8e0c392010206158a312c25703e21fda2f7c1cb0b7111a630087e486e700a407b80f907be02c631286290e41027e03c81ae802f16343ba4015871a0e2c3904007802a005c00380b11e42034c06590911f3e01e404f9086816311a4003c017002a02c406980cb000e40fc7c480792076027e14d81bd0021001e00b80b10196027c4738015000e23047b88fb5037a0db414d803310321ea40328faf07ea05b47e14007800e012c3514007802a481c003431b809e399a106c3870771001e00b80b111ce005400390be82e70dcc3ba400782aa0dc406480d321c2001c7f280ef006640241069053254e01340b985ee841b0dc4003809d013e032418d801f009e43741f6860f00ca08343d482552456483c1638135248a03143d6431b819205cc18d85ef835a1dd42e986e9059e0dfe062848e86370324049427d88a60f620b9c27d0129005e00a817306fe0c6c00b90828b6b0a6c072836d058d128605a835282a30a6c6e8401786d20a6c80f84a11fb205447fe85b51f3e00c400b45b59fb205447fe836905364aa48278035002d128680f803306d20a6c0aa8ffd002f38dc0de8016872f036c730437f82e611a4790433785b20ba218dd08702e70054903817285cf071c0634173a07600540728172848700c41f3843100c205e695f808882e702c4473829103e601d402d801505ce04b41cb8ed106363ed4018805f0f521eac907927324b647bc4fc924504861ce419b817302f20534044878d1fca17bc085849b06fd0c6e768829103e601d402d831b23ae3f94077803300be1ea43d5920f24e61e348f789f9248a090c2f78739066e05cc085849b0e161e9417e4397802a239c05882e7052207cc03a805b094216d412183371da23ed4018805f0f521eac907925b23de27e49228739072e05347f2439788520e5a2dac29100ea016c404924724d649b4965805f25c24914220803700620f8431085b51f79128600a88e701620b9c148831b00f20a440f9807500b606ec8eb8fe501de00cc02f87a911361e342208377018e0a743e990e709e61134872439781de064c3c6817d0112042c2f784a106ff0e5c1bf42e7a01238f485f80f10ff6414c7308fb50f6e0b9c7f247fb852207cc03a805b006a1fec96f431b84aa09e472090528163239c00a831b125602c4786492b925602d4070829b06b20da479b4e8386d20d4a495ce8312563c249248f369d131a3c743c5f30c2d3a0e0a98e8285630a440f9807500b6490c93682b09d0724ac0b49002925706f41b6829b052207cc1a982f312561f64163924704aa0902738c29d058d38f60d990089c17010c04948e7802a382c7388f9511ce41b2373c6e90dce1dd2473d0171e2e239c06581bd06da039414d8031058e095404387b91a720d4c71e90629cf70a4c9214e79858e031424548e78326239c7eb4e61809a398273bc447113539d602580929ce3418c73a8e0b1e2e405c00a8e7103563f5c07780331ca2405c1b8922b20da0a6c0de8e3d06a539d60c890631ce3005480b8e0b20da0db40de829b1e2e4a9c825803500f205547fc8e7101a6004483a4e71802e38da737c697050909ee13d86750e3a0baa004c29b03960022730c2790129335e0e58e60841b07c41208cd7041939b636186c11cd717e433a40638d62031a00ac063002a427a734c8331005398e02a83b880bb)) (q (ReplayFast.packedGroup 6 0x4a5e48885770a121cc41a28723252e2432913c1d9120524c64b383450e4615ec49892272462266c3b392830fea26840bb857b253f2664042819ca44f24c42bd85bd12ce0d14391832b244e1a2c3b388b51062234c94f91170a06288c962922d02ee48a2962c07f00f612ac919856aa53f10bc195896712624a7c391857b068a489c34588cb223a1d9c41882d50e620cec0bb9283258a4a1c51d52c5a50616f405f80bb00fe01f428e85b722b64b12969c6750cee1a3c361529f8e4615ec1a292270d161d9c41882d503224a7c94192d124ae0cea968c2d524bd4a7e92f8a32a44f1cc42bd85bd068a1c8c03f807900fa01ec4ca88b511a61d3c94f92270e1628b49418a5102ee285c0428f84a53f0b542bd925ea44f064403c807b244e4a0c7d9d257253e3e124cac68d24b924c62bd8967068a1c8c195807f00fa142449889950e621d3c46988d1116a447433c86810d1629b49518672932b14242bd872300f201ec91889a9116a3b3c46981070e9e3ecc3978641133a14944ca4a7780fe01f453b868f0cea17e44ac4a7780fe01f453b85f9258b19dc951c69b0ef5492e0428998926315ec28483450e46492c45a88d3222e24c2925c07f00fa1c2c340895c92e70d1439188d911c2445c91849678656259c95189729303149427b497392ee2604480873112ee0d1c2bf92d10e4625cc95f88b511a6492a818c07f00f2009400c807b1f0a40cc216842b206240d424083b8a49715fc1a38731258a1d3c0bb84ff249625e2968c7230a121d3c46988b525834afc4b949818e6207844c092d109324b042c3897ca5a314242bb807f00f21d3c46988d910ce226425e85cb12e610c42128faea547259c195807900f64a0c4be92d125a64a8c05e80bb00f605dc1ae902ea5a74a0c4be82d50e4616344808973068e05dc95f9237a46e1d9a968c5750ade24040f08980a5474a8c48052c58e4648f2960c07f00f6125424c856912f948f691e8766a57f01fc03e86890cfe2614385898aa57b16042ba8a0e9fc701e403e86991fc54aee29484cea57301e403e82c124f54ac63b98282a54b01e403d858d254704a40d752a18b12145c790529f810a286a94ec9550c6625624d5c56d068a1c8c4d592570e6216142c1922714364a5e34692959d3221728d5c0bf017601fc03d91ab0b72159a949c0bd01760d740f65257a4ae2492767c5770e461424470885d10da3b3a92ec07f00fa1a04345925ca52310242a4528380fe01ec2c29282a513102484352858bd208f4204865ca50712942b45281904649f609682fca4f71a5c14152778d0208f419f865924e322bc416526f817a02cc1674fe3842e0a12761cec30cb110be2178fe311fd498e7368672a4c349443bd525f868a47f27f1c0bb017a0d747f147a391921e8c36d525d94361c2c50b525782ee2952925c07f12fa1f8c4c052498e3a0bba923d24714fa1a1c4c552478cf61a044c64fe3829a055403c807b1fc5490631e895ea47f48fc341867d14f948fe536867b14e148ee398923a8f431e8447a523d906248a291dc2fd0e9e1e9446d523983e61e3291bc831067548d643688d9222d48c603f807d0d021a2c91889aaa467164492951ab80fe01ec871c4ab0ad1279e0188061257e231a217c935004202ec0a5812d00f201ec0ab8155085e46ac91989e70ee2438a919c0bb017a07641a952318e1626a2916ca270a122932913ca330a12298a4f3c1d913cd46ae03c807b0ee6438e0a681ae93cf01fc0f6919d00fa0474175877503b61c742c3867523563eac4f389d713c6438c4f74fab86863eaa8d5c07f133626944cc89a113561424871c40921c5279e4ed850913cd3eae39882d5235510be01080bb02ae052c8ce8935017a01fc03c807b03b205340aa8353035e1dc42b69221144228e44fa872706863eac85f8365085e1fe2910c73f0eb1487e45b88f4a43b02f405982ca9daf3b5c42e4fd79fae12f281bc73f0a4e1e0c3ac4fe3a05e3eac0c98fdc9f673f8c81b81931f65486e14f81ff0461486607291f303ee4a743a28299058e0db416c82eb029a0c5a8f9c29923e548560278094a4232e8c5c5839b16f1480e34086a5116a23cc8eb51fd8d0208f44659267067147e63b491f7840a081c39051f383ee08c28f2c0e9091d47860728371058d477e0788e44a3bb01dc224889aa3b3048417851d78e661dea8eac0e523a706f4063518d81ca461e0df80c6a197432c1f390d2a2ef11841ee5175852e45d2746c2551d1945d6138917383f2092a8b4c7430bf618ba477c8ef11a145961a48364a2c717a4309515d8e46456688b8349253545361a482ad226934d669a854aa293106c33b430181ce03647b942f985f21c0c18046258ca618928a3c0310856022289ec545081544be419880ea25b0a6c163512ba49a11e2884d2bf010d441644c88e09caf010472b510380fa0a8406350e78b0e06ba3e7c3eb097601843e7810aa1cb0bcc8f24e4580b23912870c055005943762fd90d18e8a1c82867c0b9016e1b0212bc28b03e2095c12050cd8da20ada85ac4eb0383070407d814aa167117c1ee4fed88b23fb2858c1c305420d4a168c0db01290b2616880b7059142be11e869f211d428e88b911f0ef9427e27d90c2a12b1d9483650918a7245e2836c49720d941de2e39075913223e2836c4fb250e12fc82ec86911e9) (q (ReplayFast.packedGroup 6 0x442402f5321820615848e252f588b64bd298fc77f263b0cbc3ab531b858e1a5c16753198b164c5e3c292fa8d7f071c1ad46bd8d7a031435f5315803e0f5a989c1a501254c460d28188a61f04d43ec91ef02194c362b8849909794c2e3bc911f0e9d441688285caa613157c0c4530790ce12f2982c4b50e414c0e7e783b8a6030ab41a483669db3137c43a8ed88f2301d40f987908d4f0104353408b84c6022a3f0c5a311221f8297fc23d22214bf6397874e85eb07cc17a52458522491297dc6970ee94be62f88618a5ef1cac3bc52f58abe16da979c51d0771477e0d991dea5e316143ba52ef8d1e1072976c5770b8d46868d084c2a5d71a5430b43a5806e01841d292e9908e1eaa973c56f24a90c9e3a0832712cd4b9634c8774a5bf125c25e52dd90360aca96cd1af25af0d8c96ac83f11f54b4613882c6a58b161c3ba529f8d32085c7ec82e8a4bb1a6430f46a7819e06d40c9854504b21a9c92e485383de0a5411147c18f822182424c443084a102c1d1884910a54a668b583d8a52f11841ec5293817202dc36252858706106a92ec0ef032605f22aec55d2389495e100822ea49701640db9298a46f0e4439046f38abe1782377c6ef0ede1bca918c0d700d9199e22e866707221072836c8af110540e60b8833aa06f1d1c390444f889e1012818c4a707753f6e190919e9f7f12942ea85dd0aca1f4c7e74fb3837a440a455c8ab0cad12e638284b90c253eb62bb906c94c70d345314e6d8be2185a735c6190c2e01547ed4a778be609143384a638d1a021452cc8c910b210fa51dc2dd02320bba2a4c56f0b2a1522474c57911d222ea50dc69d0bda195a505c3ab076600b220fc01b083d281e2968fce93fb013c04c495980fe01f4735494fa0ae418c329906a8407001c95c832b13fa080c4b3895f1276258a101c0072572257c4fe8203127718dc4ac420393fa02f419580bf12c625643c1873f140e18e44a386c512761a848a88203129d27f600392b9065602f405d89fd0e7a0d744af8963017e02f403f807d0c7a2554385895d0d821a7c86349fd800e4ae44af800713fa18f47f1895493fb0cac4b3896293371cf44b3c7830ead24963c185330eb1001e00389348f131c8c286857b2529080e05f80bb09b2165c2dc90da800f0cac1018789000e249429c8759140e262c32480bf017a02ec39e89870d8a0d7435290c6924b0cac3c481e1017a02ec03e899b1416249411e896693370cac3c48237017e02ec03d899b0a7e05dc29c8759140e16ec81c89fd047a167452249fd80fa01ec80d499b86561e244cd823d13fa282e88c8a07817e02f403f807d0e1e1cf496949fd80fe01ec52a85830ad21c4488c499b817a02ec03e896786ba420248ec5770e4e4b42003c00712c5245630c89038e3a0ba22a3c2631f31080e003896303b2266c48e832b0f06151c9418203120624522a3c91d0656151c81b89148a8f266c48e832b0a8e40dc481c0bf017601ec51d85b312cd151e1958079004a00648cb854712f2288c48189fd141602141cc83b91f59266e48e832b017e02cc03c8025003216444cd9283232e151c4b98979147e245451189030772122c50589fd010a0e642368fbe933724741958a07206e266a503d0371475269633f9284933b179c39288c29337165451f497380fe01ec2c3856692631cf43ab491d89b20cac05f80bd017624742d9835d126243124b3c177207124c62cb859d1499247626c87830656151c3ab49038f0614ec3ac4547817e02ec03f807b0e2216e42b542618e3e0baa11bc5212441001e195807f00f6259c49881d9000e240c4d28237133615fc13089a10b061f8c2b38569133a164424a872f09fe25cc43a84de84c3266c2bf9231068a1c8c0bb87670fea4a7a11bd283134205dc03c807b24963e12003d2930656259c49881d9000e4a0c11b854704c2413c52642618e4601e403e807b0aea05dc16a834520363e1413092368a8f259c0ec8007046e0b541a287230cf2151c2ba8177246d151e49880072506079c5264237a5062464195807f00fa243411b89210e164b544924237a52e0d143918573119622a488e87310c7a4a143198a771249001e4b381d9000e08dc3918547123a4b444d5c581140d247616a857f0e46497a2a3c96712620cac0ec8007046e079c5098a2900fe01f4531870b14be01e40128019010a4b5a11bd2931cda244448682d50e4615f4962807f00fa1c2c49087750d1e18f4493400792ce001c16a87230ada497a003c96712620cac0ec891d0b0615b43b982d50e620d143918237000e151c50d92572061151e195807f003201f4011870b0cea1c7410e82e8846f01fc03e92971222246449284990cea1794461400785aa0d1403c807b1f661cc439180bd00fe01e403e802300f61c2c33a85e50bf208dc00389ab0d1a02144618f850a8e296431e8a509357497450388c30932283a48ec32b123a284c0428a2900fe01e4012801900fa01ec7cc8f85047a26ac3858a5f25af0efc1cf8faca5ab08f420490829087210c43684bca44f15f494a50af8d2a1dd2498c1d912ce24c41959227215e006401192d5024a087417852d5a50624642b7872305aa01fc03e870b258b497c492529780fe01f4340868b124a1c2c49050af83b24a5c9134e6d817e02f405d807f00fa1dbc3c3835d1cda249c33990af1249) (ReplayFast.packedGroup 6 0x50ee685850d19dd50e6641850b18dd4d8e22d85b89b7f125c7eb4d4b9b7e4d8c6a59438a6f315dc9bc4dbf9b7e50f4a1d4dbf9b7e374c2828d4ea87b13fc2858d5aa87735d427e8deca873371c2808d56a86f116ca1754358bda1a7432c52958e464a52a19c4092851027e03d809e98bf1d3c398872f18bd50c606280b905954496465887d224950be1c1841c9847308c33f86810cf63092a16c47108da35a2a15d42b0cfe1a04613542b98a21a346dd53a98b2e140c9d492f6a85311b487c54278b1a047c29884d6a5af4b5c3bd54258c5e508e23083d6a2a71a7c32b86ff0ef536e629d9152989f0e4430b4c23984636e43468c4e98471a143438c229103137c43988809c47388c31e86431af1388e71186411afd508634d86eca83f15ec0cd4aad961a1a2c55653a78b2a4e9aa0ec2990dd9506ea0d85730ade36aaa0dce010af23682a0cc7450bfa1c82a0bc59d0b2a37b2a0ac46d0b89504e3208b60a82346746ae449389261d3aa07c5051bc950362c284a5099e3f3c1c180530775502e34a8e6ca8131d0c39054078cfa1a0455551b78fe646daa02d40515d615e458554058b0215ec6d554038a6213422dfd3750b7e50061b292d5235d4ff69fe85790af62b929ffc58115294ff66d18581160d4f462c284a500aa014426a51ed8d4a4f448f691d6a64f1a5c99353fb8dd64fe698d86eea7ef4f448f693f291871a2c45a46098c12230a9fac689073e3f5a9f9c6a50e661de29f8c4991fad4fbe2b8857d0aee366a9ddc45d0dd51d7629d875c91474eec451534d8afa0d249a653ed8afa23229f5c69b27b14b2696486f4a7d34b5c9c952cfa59e1bd29f2c8750e6a4f929f3c50915a94f9624b859709bd4f8e3a283188faf149c3eb52ed8b2e4bb27ebc7271fad4f863a3814309ed4f7e232869b0de14f760268098a7b711949ecc2ab0ddd4d361cf867f0e4e238442e934d10b6227c21e825f237948de1c79236a7af232445793d0a7ab05c42b253d389fe14246f253c98cfa4f229e3c0c501724f1a9e8c5ed0d4a195a9e7c0e9058d4f3695186eaa79712043754daf913e46f2623cc470d161a246114c47988e1a346d753c98d0219fc60f53c7858e4ee29e2d12704d92bbe04288e110b610f256fd3c5278e2b7c2bc8aeea78f15ec2c08d88a78b15f42bb857f15c54f0e0268092a7832bdc2c08d92a77f0aac14053bd88a2178a9ddc86d09854ee6228845d0de14ede25c84bca76b114420e4df59c3213ec6fa53b38712116420e4e399c7223ea9d8c73524a93ea67e386d91f514ebe31d8bd0a75b05dc56b53ab8e6a167492a53a9a0ea17121adc0c306b54e9e2cb8ddea74b18f431f8d80a7471cac74c53a1a32a0cfa991c72f26454e7e14b82528847009c0148253018a108a9c6c0c101864e329cec2a12737070c1ac539981c601b29cbc6a51c054e56256802c9d2319f474853938e6e1dea9c8c1cd018d4d6e8ca8e60a0db4d6c37c86fb0cba41b42a7535b91963cb443e935aa71f0e441c18616840f081c0fc8618a71b094c01584229d371cac2848e9b0a914e2e284850b1ae14e26284850b1ae54e1e0738490a70b13fc94a53839132172a260c86d0981352e281850d1a95152624c8548a70312bc390537fa23a4a1a9bed11d235d3cee8658f3aa6f719f469253798a12130a477c8ef0e9d197e2f686a50cbd4bb6943907525d94dde28384fb1abd4dd675e9116a6e7086430e53718d42475a9b7c1b9018d4c9e1609326a6db01541434893a4ce224a9b5c5070a1235ea9b4c2a30ddd4d9e392934c9b8714046e1536583fe0a7c12953638a0e142427d8d62a6c306e40f5535fa55e1dea9a6c67d0bd23cb29a1c72b25294c9615186c0a647140c94a4a638b02298a851c73721454c26020934ca4ef1174991484986f221228eac34524ed433606a90cc86e711841b9437181ca0dc28dec67d2685022e1a391bc807700ec045479180b61e427dfc5891f7d09660678258a14f0a6c8ea4fbd893e3ef276ec56f1db938de71b90a69d4b1a1475244118f0a1042121c0cf0485235e01888d6a577162495d52f588864c928bdc1c525e9458e0e2930894ef1a4c53b49258cfa458a198c3311249286e33d8a1a9d571a5475548c78196231a8a8c78122a139fe039875f0ec201dc8bd8e7ea6bb1d8490081c303d93c063488f008abb07142ae42378f0208da95fc68d257d4d6608e8fdaa463010c9184851853e214213bc66504ee4d6404a801d003e0934062841ca6b71c142a75359816e02e41269357805610729aac2a3018d4d4e22f84e51c81262623885c493074d4c4c1869113114d4e34c869314d527fe29485e293f714d429589ff073e27ea9a8c519099d4d3e14c8234a69b12ec086437186e207aa9a5c1f704654d262f986910c314d1e06e8096a68b072c2db4ac586860d1c562533f8ae24cfa66fc63d0c6e337a9a1c39f22c54d069a093430d0a1a0c6d75343a682388c3448db8a68319ec33f867d1b614cfe2bf857d15c14cf62c484d0a66b18fc99a533b8e8e1d141ed5339971218dc5c1533797024cd63218bd6a2130e7c1ce8b7689db00c4884435789da0d5a2aec1030ab9382e06b8e0aa66707e410e5331894a1592997c1c5202d46f62ba91bca65b1c841c3932b8bfa00b2994c3811c654c9e3c386f0a64b0de4212840aa64719ac20e51098196))))) (q (q (q (ReplayFast.packedGroup 6 0x84c03c91210059547e15486c4aa3b117c1ec54ed85a23a22a0dd51d009a53b4a0d82d12816390c04a80db25261bbaa8ec2d10d2a542e30e95058e3a51aaa76d4c128360b4434a85f30c3a0134a7694e8aa070d0c1b254ed812a02e420d54e98be61a54780867503f2544aa60c2d10d2a3be2a4ac2d9206d52361a29228a837506c38e821728d550ae13e92970ddd44862c39120a8371a5416894c0a24312cc0c18d1b1a4751242b44d1b8b0e533c2b2841d030645aa66cc1810ac910e65e28b8908722e6a64fcc6918de142463c4bed8dea540c376431b97122f3c2368b9a85a31a5416892f906361e1410b950b2a3d0c6e168869525f2013c03c831b17da0954a8582d10be21a5497c804f00f213e4a91858d075a132c2629215016a02e406d86ef0dea1a6c3578769285e1b5c0b8948d005a54340c1872121a21ca43a191212836327c68d8d351a45327e66c83450ef653b4479823d1052327a5f6c2d10d2a4be4027807917da0c6e18d83ad0426537a61dd1332a1a54725f6c2d10be21a5497c804f00f213e4a91858d075a132c26295272a16485405a80b901b61bbc37a869b0d5e1da4a1786d702e25234016950d03061c8486887292242302c5fe8c43285630eca0d8bed06865252a46c02703f64714a46950529d1549ea9382d0aa531d14a808720aa4f1a54a92c21725f1548e168853d0e8617c4027807926b20d540f6838109c65486a868720aa3f1bd496492c2aa3b04541754c9fa452327aa8dc03300c154661c0950caa2f1a5412895131e0153a625294ce9fbf143465842d1809e53a41688fdeaa2b1d1c9c04fdfa9d2542c02780790d2a1bbc37a87712a2a3f7c1c1845d0cce4a1430c81292266060c36b55158d2a53a4a8586ef009e01e4a8882130c2a544c9498094aa2719d4359824aaa23186438e85f50bee0bbca87c1150059303e6088509181d543616d82dd00594d0e3919342aa030b7ca80550b809e390aa84cc171886141c61755078956533aa82c5b1094a53e2a81c45709155406170802ca9ff115424554e9842e53a2a7ec6c50ddd0a9e1538230a387470c0f654fb8e564482a7cc5b10b0e15a40c085b908c61154377530b8e564c2aa7bc57908da172aa7ac5971bc553a6a7483ad233a0f6aa79c1830ad153c61a1877d255e0cf2a77c3ad023e53aaa76d43b19b153ae51d82ef05b600b2a74c04f0d2a539e1dc8ceb8bea1862673cceb0d4a339a21cc67f0871539609482f0a9c7085c75554e19676165459e54df8b1a4454016811709a13c262c58f08a99721aca658d2aa9bb06bc0e691c4a37f1d1c8df54d3823a0bc2a1dc34326be0cf264bcc971911344ea1d8cfb1a26141c695543ba876142c2848cf4a997534ca6554db835a1dd2a69cd230b2a34aa66cd4d319b153662c58fd2a9531caca5454d7837e16e29c8c1d7272153560de8358a9a734d466a54d1a6722e1aa67c5870ac53df62f986931ef953367f585870835532e6828d231a26468c67d54c388da530aa64c46f1d95531e2598564a44f1c8c27f9226a98b11cca168d40a9870e6428390f2a983085c30e54bf8b163a3aa5ec4b1083952ee14b82caa97333bc2828d06a96f1d0c31754b584c613b2a59c711099d128605b84a0a9630e041ed54af8c661904a128b82a95b190431e8b86a95710246cc53cd8e5623cc9e64dcb9b9615cc6c8549d873e5272a2ad455119552a639a87371921529e96a877aa94b1cf4a51c7810a6a1d5269ac7350b3a127c69a8778a94302e42dd549fa4a24dc2a4ec39d1a91526e2c684d0a933517469254978a063702991c723264552562ca8737235e23cc92a887f0df6448aa49c4f9222d44962b99124a9231d0c390932b8bf64caaa47d41900594a3e2518f2109aa146402a83bb00560872270d28f09c152363a1932c8a971c242a548ef8e5623ba9d1d287274623d274fc5031d3d522e28c8f209ca31e347285489902220da451c39f114646f2a43c4ad21b93146345867d18a152169558476a90718cc5e44daf8e4a36baa3dc32328f54fa634f93e8a9031cd424f859d1a6a1df2a3fc573275546d629d91b4a8fb164492a5077a0ee1df245fc77f0e8222faa3dc12905d51fe61a487f922c9148e291875a8c270e4c3095479823e14cc2685477805612d29e4c51b101936be6d7885c90df21bc4654c47a792311aa3ac01507bd51ce08384f9097d51c627b946f88be16daa36c0b90b7151ae08e82eea24344843a74e9f8e5e3a7aa34c0c30915519e2569132a8cb030c2475463a8ba34a2a30d11d25451e8e15683490f45517e1568b68a8bb0cac946545b895a1c82a2cc5c508e636f2a2bc323233d515643e854aa61b049c10d82ee986334541a48c30a3470e64236850723464c32a29c53b20a5514636b804f035d513e5058616a89b0ca43ad544b8766186a74ec8b51d39512622d841ca3030e648c054478be2186a9c2c72f2709511634a92f89b931a5430f486ba7de372221cc4990812141c1cc846d097a10e442c886aa3130e649f84d8fa3121d3a616cd8f0d1a19fc6164d8f9b1e1a0460c46d78dae06baa21c01d00560ee26e4cdc90af215bc6c34dc99b1215cc6e450d18be24342a20cd3f0af2353a6d3c4091d3530fe61f867f0d02307261fcda70d1a30faa1fcba50c762de2643c7310e5a321a64bcc970a0e31e2a1ec14d2281) (ReplayFast.packedGroup 6 0x574e8fb824aaba3116c94255cfa3ee2232ae6d40d0ad14ca61fb9328a85f1144a1755cb8d2e305c0428d48ab93006cae451db80ea01cc7c050cd851e476c86655c980520eeaae3c28b056d1efe42687beab8b1a6430b55c395aa1654569429f83fe0a7c11755c188b20e241ef55bf847e56f616c831f00a20baa453c62310a6200c45386449dc70a747719142ab770e442b48565286e186aac5c6912b150bfe02c805b05fd4ef634b82808b4f169c9de8562ab73110c23c55718f0255c2291c73f0a4556de389871d0eae1dbc30c53a38a064e8aadad50d005a0444175559da5aa4e4a3aec32f0efe1d7221cc32105b210e4ace55b3824a14c426943918e3615942b483912891487e90f877cab631d842c38feaab5f0d2c1b255ad8e3e1c4c27b547b85b251eaad5c5f90c5d4ee69dc86b10cdd56a620c8562ab4f0a841ae55a5863e467aad1c3471169568618f8336ab3f0154a95559d86425302acdc89511e617143668778aaf713fcabd8ed4a1f71124222844d21f556663428b96ab2f19ec33f8b988f431cdc3d091aea42706e403d80e7242556560dc8186a40b06f4902559380fa01e413f892eab2306dc26d9526ab1f0fdc033516381f6458a3e7c0330f9d56361b78774a64b19ac992558b8be619c2998c585266156263d78060ab0f4b54a81503985aa40e24c4c5791311500e2c6811f280556162988fceab071a6c9855581875e4baa249c5770a12124aabfc2d505f555f634b878705821bb2abdc8d310ce4b7aabcc6952aef0ebc7365575a3ee094aa0fc34b283d433614790ccaae31cfcab84d038d1e340aa3cc58d28f100ee066803a9d4b15e475247fd8b061ff2a63c587298d553e34c954ea0031614800511b8e82446a3cdc0590f3509ee138827aaae70f9c01b80608fff1ffc3d7805f000a088a8efc07323bd41d602391b291871c9446142bf8b8a41d43be42b9857e0ae406355718a421d528c0c57d230155be0929568aadb014c1dc556b82960b74175527981ce49e2ab4c52d2679559e14e918caacb15ec2e352cfa59e1baa9c5d38b1aaa14346e75563aac638bc3428dbaaac719ec33f8dbcaac316548d7555f8182030c360555d828e0c62aadd5012a29556638887130209555e2fa83ad0c2d50e62c39438a9cf539c30f55558ae24fc2aa3c71d0e1e0c5aa20c1cb06b150e6a678569103207140634c97a88215dc2be8d4285a350e464b40e985a203a410b9546a9df0ed4a7753238af24c8aaa9c4a509524712aa8c1bd1da5553e2fb82110c3153d635786b704a53806a0b94f51c01551e34a82850c32081c2f98ce6aa8b17dc8f3545b8e8e516a673c285050e0aec12948f18b2e23c261dc21b187510e60fb91be81d303a434a843909f2339ca0592f900aa5514109812909a2027c88a554599ce54dea0586952a0b4be4a6fc0551ccd462634a92f9281601541e983b8a2cb0b6486e4ce7a31210e407481d905a2537c0ed8d132a120d2408e9359035e325c0b89165106e20d4414911d24524e4c34d8fed1e02339aa6fc1db295610e2a5cc6b32a761bc2400d4b909fe142c67847fd8b4a407a21cc695087207641688f0929be07b472c8e79031e1fae40087fd0fd5537e34a8f090e2a186221cc43923131a540748129013e46249c083b529de084c61d816d29bd532e2549132a7030eb48bfc4a709a9340e357867099d71a343408d0298871d0c9c0443999d644b48bf80e903b20b4434a86170c3e0e142fa85f70436553c21c95450ad201ec0164439a09a532c21c8c4299d71a54675821b1ccd33ae6759546a09b41346e985791b2541362bb857d1b55151e83d8547209953e6346846d0af244128bfc11d0d2a0e1416880e92a6e44b4a82821b0426554c04f81af29f200a48bf940b285553e60dc91c52aa21644a7c930b0b5a1a6c47686eeaaa71a5473585f52a9d541634a95050c3155468e291330962533aaa7c421083a55148b5552b80fe54aa81bc7612a0240daaa6d0e30ace552622a85b8aa8715dc2e5553781d2076416886952a6e2074aa195492a9a502c97c917f070244caaa6d1ff2a960e1440e8ed50e56234488e83d900524714a6785910ef9552e08e81aeaa9302cc05e82c6aa8f186430f871d261a0ee2aa1c6952a85551608a8183035d550e20e85f51cd55506a5b880aa98f060ca63553f852e093a81bc4ab206d54f6a5b83d6903b031440e553781d254daa9dc297053a19c2a9cd1750ce154de2f9875f0d2a1dd437195359cd63c02a99c297049503a62c587710d2a03a45f680e70de903a62c581d90ee21a5407492c9232151a605a9468a95750fc284850b16fd47fe06091fea25b52ac7554e799cb244b2074c0e91cf154c69498e70aa5f0d2496b51e78d2a186240ec0b9058d1ff68f3881d04b61ff212cc03d04b154b60fc825084d308f413454ab8d2a17cc73594e89bc7378ca558df8aa570e0c0164fdf9fbe32dc2858cce9fbf14247ef552781da04d2168c1d905a1548e38c945caa171bb423f951ea9db0a841294439975610e45f05495871e106a8c4c4d50e36129c25491330c39310e6218349231150e6a1c850d193d519ea339494a31321ac6d58d751ba638043469188a8cf5454a3354a1816a52822a1c829118a150c19d54c1828646fc7ab941b854a08c29b1d3630ad10b46a6082d10d2a506ca76950b009a)) (q (ReplayFast.packedGroup 6 0x28fa511ca230a0628a252fca670c7a297a517c07d146657b451744bf892e13fc25f4edf9fc624ba540c98d2c5a29cc50f4a2d866628dc31e8a2c927724ec19949efa22e464c88849b3ab4a080a485c90b13de278c4eb8a81136539be95c89389a0708f47964a81847a29ca53cc07d2bda228a539c07f00f201f403d80851f3e3e042048177139929363c29050944f0d2c1a68347136616cc4b549aba57a24642b9890c922324442bf89aa9223244450bc57d1219284e4ae962112a9280e33c8959247d27d61998a1f0c7a285a4e9c3af26a126562c485291e8126064c08a130ade283a4c0c5730af22932492c07900fa39ba474c5292679228e94e833290df2654960486b866627ac31e89f28ef30ccc4e3863d13a11726435922d144e29544518a0e8b674ae47f1833592aa4904199d5712c9629a405f80bb00fe01e403d83332506296c2b78a21066a1634494886f14fe19fc20485c9149216cc2c9910d1dbe3f148208885032e23822e4c5c92c9621bc53f877907ee0ccc456c4a32b6521be19985c90a620cd43b992832ae202fc05d807f004a01f44ac86750b6e0f7c774842f22b51de619985c90a62592c19a858d12521dc43b98a212ae229a49418a5b0ade01fc03c807b0cfe10243bc886f07260ebc53987250bd222b432b869b0dd62a0423888e9207e065c7e048ad8cfe01e403e88ad1162227c42d8925087a08240428285131d21be9418a5b14d202fc05d807f00f23d2452485b30b2643c487c84311f891de609283328b93592c19983350b1a24a43b98a212506296cab88a69017e02cc03f8079004a01ec50183d907ae122c23689590a3a29fc204903f21ee3f041f4819321de13347f44335ac962884199928314b655c453480bf00fe009400c83350b92280c1eb846d0946147479084cf0776588453f840921ee0fd40ae8f508b9355c4b2583332506296c53485952c960cccab88335144221bc534928314b615bc05f80bb0b6e1de4540964108e23b942e44779a506296c05f80250ef229cc1d7940b26a20f7a437d28300f2008409289d329ba0d1c49447798d121c9403f807d116a232c479887d0ef229fcaf6868f14f219cc3998f948ef34a449f98a49079a29e219ac0b311d60fdc1fe812509ad0cceab8964b14d228e42bb8727017e02ec03f807d00f60ccc3af962114e60cd42c887970b6e1dcc2c389590ce624a45108a790d361a24399877913a6568c4794335817e0094010801900460cd443789f50e1e17e494c83df1302050c21749f594d20cd452d85952c4229cc51c80bf0166009400c807d25a6340c540848f14420efc238839f21e921be01280210e3612d496984e3079a424a19ac07f00fa01ec8d5856b0ee61c6c33a4333ac9655c4534807f00f60cd419985910b2e58aa199d64b14fe55c419a91ab144219fc2c3892914d228e42bb872700fe01ec1998495092e15ac52484e521260f3453c93f311e622d41a5963713e90cce5348a390aee1c9c05f80bb144219fc43785b909ca424c1e68a790e6617b435293f311e647ac46288b50cb20ccc4e95093944228e453480b3004a006450183b911d6530a437c5770e4e01fc03d856b12e612ac4948a4913a613ec39a834710de137a19aca7f14d228e439380bf017601fc03d8a5b0b6e165424c8a21081241044e9807f00fa44c420483352125592e05f802500420064011964b25320f7cb26c32f0a45592e05f80250e7a59341eb85272c95593629d873d2c970cbc3ad5571817e00944b1957107ae52941ef56498ec2591e2c18774ac8b1a4c4ac5643a32a153a847c23d211d5906341867b14e6588453f514d8d0e453293dc07900fa49eab1fc23d13a558f605e80bb06b158ee2bd8347226958e64e1823d14a958dea298962ac6b3d8c3078f6eac67160c2b4508f8d4a423ab18c21d2b414b4e05f80bd00fe01f4969562f804a00641dd559392ba564c11e8934ac5b263453e823d13a158ae5249629895615aa382c71305d1184e24a87050c2657a2b13c6971fd5589633f858111692b0e685857b15852c2e57b85771615588e2bd857715e1588603e807f0e154dce34c83b526e5587e14280db0125587633d9294a94f529ca81561b869a15ec45a56198bc61dcc37556178a3e16942f15615a572001ab09c1e70a79584607681b70269583e06e960d88a212329b5c0d32ae538666eb936b1c3158262859608ac1735b49b58d50ac1314346e650cd81aa4332b03c4f70a324a5ab02c737068e49829dfc34322220d8c11c93beac0702341435601868644d2affc4e5101557f61529256abf74cbc2b150ef8c92102421090ee9c63007471855f980960262a92c6992a4957de34c8618a15b0f9c856555baab600b2ab3c4632acd57d62559494a9b7536c34c9214ab8f034436c95c6a5e31d8497855f38b2a4bda270c73509c21df2774c4a31dd157c602984ceabdf0b5419c5291893e4a42af6c5f91a0557ae07a80f90ac957a62c684d4a6a3128c9a855e78d5e2302928c07d054649e28a9c0cb00c123de15182528def19ec37b88af0cae454c37c92508def23dc46486f70ef5579622983dc8f4f1e9c88855e381ce178aaf0c7270afe22d2aefd5dd17ae2f8c3188bdcabbb57745ea863717a15776319863d17b524ee49d895eabb700c404355d981e204d2aebc0f102f9575635d82490ce1) (q (ReplayFast.packedGroup 6 0x12424d4cee10b7126960e595a6800702840568443088a111c7b88f771ef201fcae0956700063da24d0c389227126661c390e0931b034c030498b81aa1b6423d49878526090489786ac930b0fec8e542f580ea0bd24c0c1691ed525f600c8cd692df11643678623051a440c7b39245100620cc3568649276524ae2cd847a800718840df845f0c563d94146801912d624ac0638f7301be3bbc1f989791ee225bc001497980ee110c8f449778f524b824b7c3cd037e117c0f285b88007117c0df801912d6031c06f8eef0c563d94146880b09e63d7c0018f6d21ca3daa4b5c2a91ed925767348222928f128cb0344e989d2138c3904943980630142848c0a927f1114722493baa023d5a49cc14102dd05260a4874709ed249e2c38cd89243342467e92911a0d246648c8fe9085a3dca48cc431084a3dc23e0c0d30f82242a488c055077d243606589e692171094adc49078a122dfa480c0d307e223fe3e0847a91474aac23c489f8d5e56aa2aac1c50aaa4802435c733294d1de6347953b0d661bb22e2c34b06862ada2a9d2b3169515063448c0c89830d241a58aa4866b39ac1db43338aa65742134c57f0b02363200cc935066a1304199801904d20d1430280bd017601fc03e807b14261a0411e8359210e40742a0854524a5130676f8018866b0cd400c962104d20ccc39192b9000e26cc9ac812510d613044c5890112d625dc58d8177093216ce33f912489830cd495c8019000e4d644d98125122221ac2d9826906661c8c26086810b8a2724483940b13720e4c2048aee89830cd495c8019000e4d644d98125122221ac08385b32c4209a41998723145e29d424c940b10de23841c984c08b8b08f419a92b9000e4d64192826900fe01f403d9083203610240bb890c8b67006419983350b664ae42e2892f0c0a284c134893f081219fc2f6889f0e46340c49a45b3803224e42d983491dbd16ce19980190c0a284c134893f081219fc44f872327ad151e25194088a870fdc30b4019803216cc49c401984d20cd41998543113e18cc2a3890b0e4602f4059801900fa008c1af88a3125e087416395ed069225744659267115224d4ac98779067a4d640bb88fe913f14fc44f490b80fa19f4345898b2bda261a3bcc9a5047a44444cc45478a8e0cd434b82690a7e01e403e828305561de444fc89f254a26aa3bcc543066601f419a88a32bda257433e89350686193639191348a8f39bc19a4543866a09a429f83330e4601e403e807b114657b453685b313d6151c4d487310a8615b4aa589aa8a87271c16a834323fa261493d82ab226a0d8c3d392d90c9a150c41b4547938e14fc19082d926b224844d581770a8d16ce00c80230b65151e05e80bb06b23c44a408a40866b0cd413483332c42151c7f187791502249c391935903b226323bcc269066658847f19247127e15cc3918779119622a44a380bd016624d4165890b047a24ba485c269081201fc03e91290d9e41fa3bccfe30b8b21ac0ec8939068624d22a3d62104d214fc05e80bb016601fc03d8fe3024a26cc4fa82cd06a6251c49a85c50ef2151c58d8901081205dc81d4779921625ba2e2c58d013d151e03f807d047a26bc9448a1e84d309a4941894a84d301e403e85c504d23f8c34b8e6f24f60a1449f88a305560824af6889f14ce151c51383431386241c2c38778913f15b44888779823a027a2a3c07d114657b4199872310ba227cb0089bd139a46f44e34269816602f4134833310de1de443582c70a8d1de6391811d26b2076c51489a1130225f4916915913c5151e134886f066601fc03d89110ef2250c4bc8547127624624bcc07f00f624ec4be494380f6278c4ed89d70ffa3b944ef45478ef22444437833300fe01ec2a3893b8b0648cc2b34547941e02142a345c986423c5a2a3c9c30b8a2444199872311921f7c465926700f201f42e49639222209b44d082090a8d1de613480bb016607aa2a3c3210a8d1726b108a7884d321bc2e28333040626cc3c395a126b2041c104886b04d2079c4888723116a23cc03f807b0e56494c3bd85910d361bb43b986950d1e159c2e48a5084d3080c9ac886b1222568410489b3020e21bc199801900460aac10e8943137e09a44be89770ef224ec4bc49bfa6b226f44e18779127626fa4a1d62126b22954519877912762912134c3330e4609a22e2c94b06661c8c05e80bb01661714b108fe312860b344fa8353131a251c49a8939125e26be11e807d055a41f24c6ca37143e27cc4e889af14fa26342be834305aa47f24fac0b3017a3f8c166962100f201f4190935913ea287c493962d131a02147cc49f5864201f449c89471dbe0ab449a823d20f5251eb10895c928717147f1962118460ccc10189b32b424d640838779128e21ac4a1893b8e46125c27f8ed70afe285a435ca27120e0d14480477985b21d8425590d10871171600c8023145a27d42e285b3840616ccb1845c58afa24ec50183330e4601fc03d877910ba22d444a886b14be142453885870b8a16442b5849509563f5c74c839f0e5e29022e2d5650b8a11c44934a718afa01fc03d85670ad2164424a85c51fae11c41cf8a7090d724ec50183330e4601fc03d85830ace1caca3e477990d60d0c3bc4a5f94be0cca772c72f244d299e344867f14d928fe03f807d02bd28a603c807b21cd288e51184ff0a12) (ReplayFast.packedGroup 6 0x111422684491ee63de47b882a9244907fe11e8b4a81ff07fc06280fe83ff07fc7b989c708a60064063435386a63daa0ffc02f0556271c00c80c703fe260477783f3005e1b6423282ab0c560f2c3778b86805f00bc7b4435382aa06dc7af430b806e0f9c3e04305852e4b42119c29f25160a12111c46507ce24643e08379131a1a743d488410819040e1f885c111fd00be0178621044600bc00c89c70c460c1c7bc402f89063de400c89c7005e3d942d08233018d00be08184831ef200644e391fb0882000c22f845907a20f2c7bb8f71060a00bc8b5822b13c50c164c08eef053200644e380111ee60fcc36689df1c9226343e087b10f663dbc45288630c8a11ec30285c1076e3dd426286271eda0db418583528207040c111c2231ec9080610082308207120c7bc8019138e16841b080c71ece040c922920f0f52260477789b90609168600c89811dde271c06280111ee61b3449581f31ece45d40f78f62890700644e38307853a396a182c98125c23bba180c019138e25ac06341ff9ed21b644e6846108b23de47b8823103ee07fc7b186251ecd088e182934e826f273472541338be61872081c9cd114d03fe4e380190602031a056c45b0abe106a001c9811dde04cc310810305e603fc7af89f3005202b47b28f6d1ed6000c04e81b703663ddc7b0845f06d642c47b381f30446483c3d492e107c20f5c27289a0800702b47b289f3000604cc3108f6d026e040c17989c706b904de14d82a11ed23d9c4e682f4815b040c1798027060208ba001c9c90006028405684410266188407f8f5f13e603ac01492e107c20f5c26c813522de1ffc7b2862b1ef225bc4d04003815a03fc7af80eb0f5248ac09a84d9026e000c7b941378052110407580ad01fe3d7c3d4922b026a13641eb89c707fa3dd426d8f77026e120c2dc41378f52483c2208021138e031c09b8f6506030a947b64137826618844e392451eda440c7b3413381fe3d7c075802902660f7c1ec84d9026e3dcc1ff8eef060202b4050813523e2077a180c02902660f6409b8f7307fe3bbc1fb8f6f006e03fc1f083df09b23d7c07583011eee06dc09a916f0f5e0192180c133026e00844e38f6d0602089e66b8802826f00a409983d907be040c17989f3004204dc7bb84e51302089c0568f6d214e3da44d28f671dde3dd44ef83e11c8e4b8436c87b10f661e7c43195c7056611ec23c868d0b861fe2113c02902660f7c07f89811dde277c1ec83e109b23d7c075813993b604d209bc9df01fe3d7c0db8445139200a409983d907c20f7c26c80ff1ebe27cc07581351c8a45bc0009588826703fc7af89f301d6110422f845908a63ddc7b88f73036e01dc4ef8e4508a63dcc4ef80ff1ebe0164220845f1eee06dc4f984591ee201dc44d87a90052136426d83db1eea0fe42008f6f2ae63bba081c10308be3ddc07f8f5f088206dc2298f7313be03ac4f984591ee201dc3cd41038036040c0998f73026e4e647774137860e3da4014810307ae12bc26c83d901fe3d7c075813709ca3ddc0db813922de273431080ff1ebe27cc72487ff1eca189c31581011ef23d8422691de826f0c1c7b489cd0052040c1eb8f75026e45bc3d783f525c104ce4c08eef026600a408183d7044e3ddc2728f75026e45bc1f887af0b41089e4ef802902060f6431083d7095e136407f8f5f13e603ac72481b7088a49a403982271ec23d94080862682070f84081916f0f5e260477783071ed216864e692e083bf0fdc93f8f6e82670c1c7b4410387c203fc7af8029138e39247b68133013a02b40db81b31eee3d84080810303be3d9409b83df0b4202c4180880390663de209bc0ff1ebe03ac26c81368b430c1c7b489f30052271c72483df0c4202c41128f7910061b4443189a883bf0a940ef413381fe3d7c0758132860f08cc01089c70b41077e01089c7018e03fc7af80271c9206dc0d98f771ec2077c0808627046103fe18380ff12d63de207fc30701fe229e7b4823385363db207fc307018a03fc07e8029004e39244538f650c4e0f7c0a38232914f283c18389f3114e3ddc2268623139a0bd47b382a11ed926861fa8f74914f27344f980290036009c50b8447089627d47b98f710c4213cc719958f13420f847b78eef0d9e239c45387b10f3e22941598e8d0c89285e1838f6d018a02dc5014a0f860e031405b80fb1ec2008405681b51eee3db466b8f791407271c41943079eda271c1ae83071ed527d607e80fb089a112c7bb8f7122fa5702313c6270c5a1c824f9c9f30512009c117830513e73d941468f691eda0a2490249eb93be4b844f3d24d131524ae31182950446200c431892a93c7271c7b58f6d05363a0a4efc0d31391276e8f892e08f4f0d0c3d349d78bf219ac31749d18ee61bd24e6c0d11393260477749c7837a3db24d7c0c3016a100498a806c92f31b1c8a1496f889a111c2258f771ee63dc41fe95fe90670064063910305120a9414d8f671eca3da40f989af0446200c419879d0ca625bc7b8492b852a110422f845308b23ddc7b98f7107e6034c4958978938711841ef41c7838e052a182cf6b060a3db24dfc0e506f526f622183790819229e7b19635114d26e61f083ed07b20e047b749af8032188c72e8f78844f002c006822693573de406280b7088e11342258f731eee3dc41e983cd276617e4af691490b4a)))) (q (q (ReplayFast.packedGroup 6 0x330e3c18cc29d5f0e049114e99824a18aa577c51b15dd3a362cb82be9d071a5c00b4e6f8b2e38b2734c59724a9124e39784929cbb1294a014e5b82460ec42694e4b8e4e3b5a724c73525664b543be4e478a56134271fc3a9099d22f62ba817728a91b6e3bd88bd0db538ae71593929c6b115c1104cd999b2412a716d1af1c574b54ad747938f0e1e4a702ce051c5a1a947174e058d3e1a847154ddd8cfa1a2c6044dd3864256d4090919e9a1350e420b80c7124f16bc493426f869a02142c0912704dd341e346961a9a0719d433782a30d8533f603a920899b717744764cd9a87a178a100c31706320a941004a758efe29d219bc323066d330e1968c3585d21c4c3ac4b0b8a5645e2577c4a31e42133c029838107752b4e16c9466956b46a417d41338d2204ca551c2d511892a8621c95a0950313ec97647bf807a0e8c3df80888dff179437f92a30ce129f66fc851d1bb129e676a88db107e540a53ac527244129c628192fc853313ec14c415f88d2057a536c57d24a9299e2bc941494bf1e1c4d546df8dc61b7c3ba454ba37623cc414887f0a960cea52aca5515460d0c5504a5586920d1455a4a45869a0d1c5fe41c58e4e3f9a0c6c187031a07142b14a41948229145c94a51802a0f5a522d21114820e645c04a41a2124842087c4bb021d28de307806525d20e9a519c0ef0f9d28be224913c945b014402681ae945303e49ca46598cb249c419c4a27a2ca523a50fc69725e1285eafd90e2941f3b14ae24a03842e53aa4fcc0f50319189610b87730c4a3f6417749f5896612c489949f38f0a26aa4f5d50d03da1c824f1d4c5285a367a4efc67513b7117494249cd9e4e42841f3909c93930d1c94a49c7a72e38124dcc68f0bc2579a4d5c75f1fe526a629d87410eb526963c386971d5d018e359806293435434177498da492186a4c0c5f1289525f6ade95a085db0b64190812105d925be16c83211e2125ae2c0876692570c8419b491980a2011c0b748ff85b20c848df4303860608ac91781ed2a2a2662453c2d92b420c7c1ba9219062920ce2bf8ad2902f01fc22d918690070e7c86f47ff8d9a1b3c85c47c18e221c7c18b47a1854e19c23c9c2c106e9194634b848c8c5714747904625875a0ed426694ea8bd70b7408a8fa68b870d343468aee898b0d3434680850b024f12225c67b286910361d784d30e364baa1d0c6990c390d0638787111dcd0c0634d958a825f04bc38987110b1a04a4175816d09a10ac63e8810a825f04bc5d04295a69256ea097c2b1060213fc76a88d1223a46bc2c882950b0e1c442b2817106021c4c3a182b1025e0e845aa84ff29f61a6c76a88d31052125c39187290e260b5491488c506820d0c11c86512b16518a1d0c5871b9a336c9e98ed511de234c2c888290aca05c4914834329310a56180812f0e860a546e68dfd27a60d4e2ce88ee852b549418082b1052a0d4c61a859d21450d4e158829517420c049f787230e1e55ec1c986170cf245649c2834508950a5614a83018e862eba097c743025e234c5d787290e9e0a5627f8ba082630bf426d91ae825f0ac40c887230e5220a443383531742103416a830109fe125c76a923b11de53ec46288d1026204bc2ce85e90bd6207c17d8295098a1d9425f957b074204243e69273085209040be8340898b57bc91482410f2605f2180c2b1081a0b543a18ba1105206443898711098a37742c38301245205c42b285c30b221e822e1c8e50b4303c471f44c58e4615c46cb8689116a0c061a18300881b1d0c5d08cd310ce0bd4661435386a610346c44483847a0b541a28338881b0d4c41482b10e22103427f8483118615b466193ef291a05c478688ee89070d14661444b8e265174653440d86a61d0c6cb436b8d364f641b1435390ce1d0c5d782f517410c06a2e8d1685eb13fc14c42b18e8a2cf214cc497073e15f425e42278036045436b4225842a04ac1774223961615fc2bd8dd284430aa48e941df9c86007c9da413785324a2cad282c681ff1af4361845d0ce9000e7b6800306d63daa001cf6d000602dc4e38358805f07dc4cc40058a0614246834003826e000c22f83531eed000e09b80031ebe3db40ef89c7044d000e15883011ee6077c01780ff1eca0a344c08eef0006271c0a582f305ea1ea490789f9044208947b380050c4201f4ae08e35018e3dc47b782a304463de217ac2b106023dcc4c08eef005e27349b592e11ede0f8497142b19eda04dc0ef89c705623d7c113c1b3036e3d847bb807b044d0ac61808f7303be00bc4c08eef09d613cc7ba8f7707e217044f54137826e3d9c4e382b122063db2158c9811dde015c01789cd01fe3d9414684591ee2117c7bb91dd102e0c047b984611ef21b4415b835f026e3d9c4e38ed31ed904de1808f7303be00bc07f8f65051a260477789cd00ae271c03a82f524861884935936b1ede0e0409b929707b23de406290cd06be0ac47b6413793023bbc01783e1026d0c062068453060110367bc8f6d08a6280c0efc02f01fe3d944c08eef139a271c2208f6d22063d9c2068f730906077c7bc913f1ede00dc02f87a9241e188c922440d881a3ddc7b6844708863de47b8807f19ad077e4e384831ef2112c7b89225088200bc07f8f65139a26047778f6d22063d9c31089ab248a202c90787a903bd120e2068f7712fa3db2206cf6d138e) (ReplayFast.packedGroup 6 0x64853427982d6434c0a9900501da016416e81fb008e01e40d2802d206a0ddc41d8275210a41ec0a8c07300824c243e6878d04f207cc83241379e7205447f0803305d60bc48cf8191085e04dc0d281571f62434c83f8fe70f5647bc0879093219105467f08f3900660bc48cf8191200a03b40ec810905ee1ebc13c90650fb643040a890a084f3473c8604137a33e10bc7f0903501de01cc019805705d60b7417881fb032204243e690830192032c0688fb12142013413c813722ea00b4832908506ee48e2841cfe10066064481a80ef02120bdc3d7919f085e0bac178806120fe420a849c0552a3141fe1f5907f00aa43220d7c2eb05ba0bc484b81af21323f847d881fb0e3a1c4c38f807b008e064410e8a0b03b24bac84982c9214106be7d882eb0e261c7c7f081af02a61dcc3b890050322076484990a123224b2416450979f623f840c882f105d61c7c38990972133054c8025097900e4284849c0ed019a00e476381090fa21ee4043825b210a573c860508382ae434a83fc3eb20f7546486440f98e420bac07c89989fa301d41459242967b2cf45a38509166d086634c82192a9e282a71cce3926e115762ae932f0aaa13427b5c7130e3a18ba76cced91b661a346254ed98d161a246134c5198a2312c3408e249c371a2c3448b1a9c2b1a144654e118b2a3daa55acab506c9383e414887f06761c248914e0da32a3b726f8c4a30a3a133c77483812a39022e8db808a9bdb115c2484de581be063a6f1c5950a9516ae22e841a829316ac0a44daba5aa46ea10cc2190c2d365638e871b028e0412687ccc90d12338a563c2392bd92b0ea098b6c91831aec46042199d8a086430f4a7daa9e513a2a5c1770aea152a49dc0bd2a021d1c90b893a8c9f193c9504a678af638ea4f1c8cb24aa499c3818f6891c715e42c08b08912b578444a846d0a0e172a462c71d040119562558654912f2b0c2bf8577158d22065c98683173121d6325824090e7343c3528d1090e34dec69446558ac612ac80f881311c5193e3e987fc89bf1c4c38c871f2ae9071e91483391dde47d492240fd81fa071a1edc71d0e261c6438f91f726ca23dc317418d831a15a21a9c51d0a62202c1eb80c528461c7438987190e3e41fc4f1852d0a62147429983d7017e048c43983db0e5e13e4440872308be0314a1182d306a6094c32a435393c614b4298851d0a660f5c05f812306a621cc1ed84f911020b4c24f872f0e46167426f887110ea21fc46288f925ee193c885857503b22a521edc4f911020f5c05c80bf07b6508c71988971ab619046f28a670c8637aa44bc3d708be38cc405859516f650cc5c6488187b60f5c05c80bf284638cc6f883d707b602e405f94231c66383c6b886430c82386c5338e1490e713e425b887314fa36ac70e487390160f5c22f8ec11c6613e46f18d95101638cc1eb80bf08be378c24f80b907b6508c27c856f0b261cd444084df10e6225c6f68a6728b235226f6c593110237b43928db29bdb164c24f82d31102137c43888c50bd236ca6f1cec11bc637b232ac49f0b26137c438887f118a4434327865521310d4e40583d708be3b0471984f906a6383427c8df78b2a23ba6f8cd5f0c8637dc3208a671be1383e397849f0b263b62706cdab1bc7378c6b18d991c0250a26d5c593093e1cd426f88751fa10d4e40583d708be3b0427c83531c3a37b46cace011b561cd4440435389f236541a98de89b2b13e470683d7017202fc1ed94231c6636546cb8d170ae619fc66983432685365639184f905a61cbc24f8d950b3a137c43888c50bd2190c6d18a671b51365639784f91b29220624f88809c1b35d46ad8d711a861cac6cac49f0b3a2206440907a93c7147429883d71016117c76089e316f9299e38e8713281651140748695076a024c31786ef2a0208cc09b49e38a3a14c41eb880b08be14b44f18ec11775278e28e853110160f5c22f85331c66508c84983db13c63f147068ec109f2147476a88d111b2447444c8a67250e3652706cec1018a383c7068da108da425c87c4e0da1fe11b46d049e390160f5c22f8ec1018a508c719908313c6383c70884730d3e43fa4f1c80b07ae117c06294231c663b044f190f921fe383484bc65304a6425a706c6431c19424e28e853107ae202c22f8ec10a5a421e5dd85971759420e38e87130e321c7c83fc66f0d26574c33b41238226048c0164e3581ce38d283ec4fd27c941ee2b99290a0a3034497045a78b06169a825c68f27713db60138f6c9d4315ec7504cdb87fa336a4dec4251379391e2c48e469cb714c472d4a1f8f0e287a4d4c3291351410613a91b08fd7482c3f54ff38bfa57527f4c2c127793f9e01891529fb311749924f558a323d52760c5851d8127e60d189f89d0f1a447434fc58d1e579a7e0c07123b53e5607380191c693de606e8e3c8ed31dac3b48f778eee1bb27bac7272709210e39388429ee71a3ca894ce78d2e339a7b8d2ef299936be3448dae8f471a1c3d14f6f8eca4dd27b6c01b22413dae2bb91a29ed30d0c19d4f678d1e52e2766c5791d993d9616f94189ec719049d74f61870245fa66dc45319b535666ac85971ac91f863f095269ebf17048604f518cde19d423093549e5b036471e4f2787ee23aa78bc0d926253c3602891b29ddf06ccaec4ee184b6576a76fc1c322053b5e151866b1d51)) (q (ReplayFast.packedGroup 6 0x15e46a4527f80aa445274fc1771d3d49a6190922ea49304942e4522f824a467a45ec49f117932d655b857519693c2e26a8f0b0952129c10a91448b8b17149178ca0a29702dc8a552478a5a07aa921c58d1f9e134425494dca48300741255031841e4452760c58d02523bfc89e933d00aa40c25f8d40d1d811e9e11e87a6826704cc650834917e148fe17191a2a47307a40634bffa29a2c620bdc17b170913062608ac1069a2ffa91ac4070ad548ce1a29294a45f0d0c1a38ac08a831a2c2a04acd8afe15f45664ad590ba232c434926715aa33b467d82f519e12b5656a823d222231e463382f518d52b566a28d8105ea357a304c57f0aee2b52303c72f092e0b5430486070c16210a916cfd70e024a52913cfdf197948963989294a447101c7e248338ae220ca90bd1b928e6515a908c34305aa1cc4abf8f75038e0bf23e4c63317051d362f4840909320e7c2be83431fae16cc9b3874d0f91483e013947682670d141a18bfe813302644fe804d02650b36a9d80db0599482609284d4a40f355ca4e8d7aa40b4354ad4802ca3fb11a439051fb89f23f3c40051f5855a2c628dec1272a1d3cf63c293ca9e6f085c34c89149e1746f41774eb982523ae438f95e89dff04a475c871f09a13bce77f8f0b1de63cd479b86a71e7947c62bd8d8e917b0d1c45e51e98d2619c28eec2ef0e3e4cf28edc58313e5474e3c290aea39f14fc20d51bd8e3e13528dbc129227946c63498774a357466c38f8eb8a35319e430c51998d3630428c3c509246a4de2304c6091fad098609482612bd145fe2bf957a93ff16244ff51538b12178a4d9c125140d13261a28347155d0d4e33c9187188d0cc619889b323320b7438f9153024a3e94195835309aa015401693810f6d0d4e1989165024a466438e91531f4a1dcc2648617043a007c1a94f6197122f5c31a8bdc89bf0d141a38a82866326cc8cc82dd22a604947d28215005a3d841c4858d06621dcc38e8fa5240e078c0e893c31ea2137c9584331865604948cc8fa5042e4594298871306621e4c89149b3824a26ca8b2c1250656467c10181251f4a466438f84d300aa0cac16e95690e260cc48cf915322ca00b41d6917f2245468e02a87b6a32b0d141a38aa4a30f19bc33a82a32ba5137e15084dea2ff015410e8793134a074447680c506b945f65a5864116ad459672d9159ab6a0ea4871515385b64662801c3af0a5e1d543b78771200544f62c684d6a2731c3c388852f1dcd44be2fb81f70c31231e21588c6a253011403650bb8d9a1b6485d4e239c4638949d28e2ea24f01ec9b7512585da01b2891d123295a4cdc5ea512397c64cd45c4512188b257d4405511f803200b215ac2b503d9443602483fb221508be023822f2217037c0365109958205dc6794f8980e201dc7c451038ab6116ca4a422f82ba08ba87acba3177a2a5c5d88b57267e05dca4046f78d3e1bda117d0f502d208ba87fc7250e4e375a87ec2ad150543e634b8410a1ef516caad422f83ee011c17582d9045e02f487850f59fb64d2a878c3c72a1943be00c95b4a1cf048c26950e585b24b6a870c76121c1438e88a95b2a1c31c8486ac4b3096200b2866c50917510e3e1c79164a17313fc2848baea1630d2c71d50a197c62cb41568b74a13b03941b682cc82ab12ac11b873f0b4a055427b5099837e178a460c5f31182340a84bc57927fd376e6e28e1f1bf613ec6ed50939c2e165c6f9508583e60a44120507b87f23fb281ac6930c02091c33848e391c62ba42bd8da8a00b12cc0824fe1a2b652da7d8c4db1ddd3b1e0e187f69ca3034496e88e69c9b1e3c0f182209823445c88f93928fb72a7c3198a988297052c1ec8fed0ce61dcc40c4799aa3a456a3cac50b0a1230422d7c1850b5e407a3c8c5810afa2b3a3c6c4ab09ed09e634786ec82a34f042bf857d15d5052e2ff84190ced04dead1834d17e9021e87e86cf216d016e7f08137200a204c81a80ef233e0bc4175842f03f60b7413c90a1254e45d49458fb1210a419401c819303e6016c3c680871e7205441bb802d00aa43240dd814b09d61f3c869415181de01cc72840879fc2401409b8813206a01cc077919f05e20bac217827921424a9c7d88193251641948ba908503e6016c04382dd03f61c4c38f8ec7008e201c83a81590f6e0ddc8698a0b02a24322043c03904aa0854a8683770f2a1ee4043878d81961e4213cc2eb05e240148cf842f026e204c81a8fe1218241ec10a91cf2a1a41941bb878d04f203443c8c1531e711e3609b8fe100723ec43c693c284f3016c12a80ef00e639347d88275210a07cc3c887990f560bdc3ed810904f23ce2726c0ef0326393283dc2eb200a4304389871f05e23f8409b8813206a03bc763907b2b9e3ec484280390326033412d8e4ca0ff03649e15005826e401406c93c305e140161788fe11f6200e480280ed026e41fc12a82eb05ba565481a8193212642840668e4ca0ff41fc8509093a40e430283fd07f03f22234860507f9f623f8409b908520fe064c81a959502020baa841c5f909d141fe12d80cd1fc200e480280ed1c9941ee09b804d0f1a02420d7d19f06a904de0d781368f1b02dc05a919f06ba430213cc1911c1506be7f08191233e0bc41758153200a05ac07690d304f23ec40d7803904aa04243e687d124561ee4ac8808721aa0334850845f2182) (q (ReplayFast.packedGroup 6 0x1d842c483471d1e27ccae58d81047a57bc41687df115e3a44136419b868e15d40bb9229105e1fcc0cd94811ac5066e95081070335087e56e8d57052235ac2c187610afe0d1c3c382d5043e3a3c97d89f32b9652746a48c171b0208f42f495ef0cb220b434d87df10b209ac9ed843e85230d1c16a87250e6e05dc24c9229105620bc45b88850bce17a426e8e60802f448c0ba802f1af631e465e82911aea1e1c16a87250b8a355c2c689ab1b02005c6b58a1f2512305a00bc5c51aae16344d58d810bd219f409482d50e4a1cdc2b795610b2a497c479921f182e227434b80170c261c6475d45c585aa15246b587610b0e26ac97d8d81123a305a2a4c7250e6e55842ca849911e6487c43f85e70bd2152426ecd7d24463602148c1e102eb00bc65e8d7b19f605d46ba829115ba0d0c392821f14cd0a4601781751aea33ec65e8d7b0e4a31e41488d57043e33ec65e834318f24b4495142918e4a15dc10f83430e6e4b4c73488cb24aa35ac6b192670b22327a0bac02f1af6087c67d8cbd06861c9463c81db15ba48f40ba8d6b25b6355a10fc6891a9105d62bf87252161052e2c8814a805f0a44198802e8297128c2c492a10a2e3362017c5c5052200bc0a581751696079cb058d4b09ba0b5427c87310e461824303882111e60bf417d8633235e1dec096821f0c9e354a400c3471bc5182616a84f90e621c8c2848609104223cc17e82fb0c6646bc3bd812d043e35bc327c5910d36456c1ea91692a79182663795a28c0f568c3448d3e83e71d842c18e8e82eb079c5b8414b8b8a1cc4148802f22461b1c76a88d311a220a488e881f0c9e2d2c16a90a3068e53ec91d82fb245257bc0ba8607029607cc26ec6090af6353a0f9c1f3089a06dc39887231392241c33e9085130e20242f38d391546137409a414b90520d1caf7823924521a6c6a88d6d10665784943864b1aba35e4af6814a8c0f3b544698829068e57bc914817702e20b54468881f0e620bec85194fb089a48ec0db85910b7a20043038583203e202c2b34607868e1cc439186bb1a9a272448386070cfa42142d18891101d20061a38d51106657843b085830cf23a3a327ced511a62b5c55b94fb0d3655f45679195154a2b3446145c5a2460a440178c7106622ac4634857f0e56315c56a8ab118d2359c62b872309fe4aac6368c67093205dc2d9863318ea26e46394291805e448c2e282911002193c43a84f911ca0b545688cf7158233d4883857b19f12b465f882d50e620d94a008fab156a20dc31984db18d523962e287231972328455b8cb7195e299a43ac5c51daa23bc6a188d311a2236c41492d5107e48a4ae181772a0633ca327c8010b8a1c8c62d84f910ea239467b8ac115a216442a58cf30c9e04948fd4ad18b121e142f18ced1f7e1a2491e8cf291cb16f45f888e505aa13e43989401294e3eac55a86330b221a6c09684db043e2b647f08ad099631294ae64bf1904e4b4441948758b8a328465c940110ea16445f88cb498b7171476a88d311a220a46a192d524524dd4884480198e2315c5588c5b2a061c8c41b8c670d121604ad14291805e17141488b3310023f7c6a58d132c1613646584b71a7ce2b3a400c4f90b8a2dc416a8cf11ab2356c67788010afe33e667c868919d933e63918633254e33e26adc5bd11cb0b5439883652802529c7d58827156a20dc319844d09b623940bb88290b4657bc445926d2489356627c8d5119ee13fc6ae82d50e625004a538fab156a188c2c8869b025a087c7f08d7699e32b3c56b8ac109fe32c616a873106ca3eac55a88370c6631ae41481c696e317143918cb91962328455b857f10eb32bc71d4291805e1714635873119e21d3c46988d11052207ca7d8d4305aa48a4af7923b05f607cc1488d5926ea1cc43a788d30e462b0444b8cef1392230c303887516e23bba6a1c5c526ea3282678cc6b0b8a3b5446988291a8648a46ac937502e21c8c5608cef02ee15fc67986070ffa33c26acd37519ed350e2e28cb919622adcaf08caf8d1232ba635cc7118ae2ac4634872b0afe2b5656a89c8805f07640174907868a230a3a6c4190cdd00be3a6890703b600bc67a93a3233a33c2017cc6b005e29e2659cd590b2a16746ad402f89f2047c89e919b094e12a438f871b0e2e1c448ce858d254a3bfc01794ae98d735b49d19410920f1d340ed8cb727464674659474d8e9a1cc45a581db18d6241c6898cf521461d3c9d185910b2a234c6788cf31052327e2c39039203d241e5bc890726e931be3448d4298d70d0c5b0474da24631c462b874d03b631bc9d1919d18d51d3662d874d193e29e256ac68918cd1d366348c5b06861c8c3c2858b135631d433e874d0ec24c645f48c67269a15f420387e315a91d3633e8c690e4631b43a68c66a5b74b54465857b136635d296ad11d24ce46bc2c892c124514b4e2ca92e6a5a350044138591258305c499852a39ad64674951856f03b635d2748c2091d2228ec203818ca47b05dc2ba923ca57b0a7caa052ab89f20b4463585830b4a1f8c1c486548f231e4469f4d6798ae0d1c5584833a75a359a35dc8330d762b3a953c737116a495441088f30b220bec17e877b043e04b434d8fe0a54735ac9d58d628d7715fc2ba8d4c8d731ae435d80c6a52308f494851f7a3ee094294ec5731a854a46204849f02ee4e842a75289a4be) (ReplayFast.packedGroup 6 0x1cac1a292d2943f1e2c5df4325943e12b4192834f06a2118456a4325864a1e4c56b4bf18c661a2c5934b71a662116c0c64a1f895a2dc41a88019056a0d6450f87870dd61bbc8c795a12b4a041c3b9811d066210e480b8bf121ea570422f856697e318cca4187c91f5a2e925b8c4ad2afa2b5a587c633290615e45ca4ad7863e5684ad295bf15a305341894927a7fa18cc84b8b948f9318cc5d947c78956249a1accf630f923d8c5c042b586b212b415a80190f8e2b3e35b81d124f11f1e15a8359159e0d3c1a8801908a61f1a567c4ad056a55f43a28ace86b312b415a8ad1069e0d4456a86b5134a25f4ad0823f06b12b5600c81e3018d2b463a282b5095a2694567c2d9063e5684adf8314959b0b64956418d894a16140c680f50ad12b0616286f4913f57b4357889f2afa214255dc5710afa2e3a55cc5770afa2e42558c0b528d92a9634786af0dd5287e1a8834f11c90ad693482b4940f089481849ff8e421db426848c38f0a27fa2fec761094a1c822fdc0190c5e1c6c2fe85fb0246230a4c3c7230ef623cc47d88b5107e0d8c5b3854710e1230e1fe83f709a516ee88a9528808b0ec4202804509ad0ad615a84ad079a230c2dd81cb0032261c35a8a06930f16ec0e583cb0032261c11683588b770c8416c87450b760c52503c6b7130f16e40f2c1e5018d230e15a85bb095a0ad41e688c30c120d663a2801906b218ba2ddc22b078e16ea472c47d090a031a46fc5770b2e1c8c92a48bd8f0a14dc45e48c389f2203c3c28481117b1c5c35a9618901f42e44074875a92e3732407cb9d0a062e8238bc0190f0a120429b81e5118658622e6c01d0b991b7614790a48b9b0854177804b19cd15761a48bf6856b0b6415a812525690ad643a82b50d36261ca7d43598bfa239215ac875056a15743b085b106b1157616c87450aba08ac00a85bb8032374a2aec2d90e8a006431780150bfa374a1acc74b0a7a261c3b08a071dd50ad643a83590e2e0ad42c8869b095a1ad42c4878500324c2c27c8ec10aba32c4a5085bb19ae42640f686dd0b991c5e1ac859110ea261cac182b586b212b43c282d910ea1d1400c88bd045a287c52882b50ed607b400486ea86b30b643a2801906b21624092852d2ad2172426b8717095238c44cc435990ea261c3048875101e0c84256878505b21d1445e822d143e237c1ac48e58bf6374a46fc8e514a1203e2568019101e237c35a88c38d6e230a46fc4ad0f0a21d43a288bd045a237a551cab90b3a2aea50fc785017211fc9fd435980320d640638317090e26fc3774a07996619044d7d3a7178d261e3c88906923b357427f8d50920f2dec27f8b7891cb26bc1be48df8f0a0064407961908fe230e0e980c6917b3dac31787150bf6294471980c501724fea45bc34b14a921d61e9801911fe08ac6e94833abe21342407c78501ca121c4e895e28f2319042858ba28f171cac2b785951b1d1b4e3b987710dd9152e78684d489c31434320940e895b1d2caef84ad0e961382256c74b2bbe152c0f3874b095a18f45b98bb72246152c391801926b22a743c58ba90da604945e18b5d0b3a1e423c5c4970c7a4d6454e857f09fe0d2c9fa8b988a971d2c891854b095a18f43918bcd176e1e2c5d48531024a2d747e787910b262f0a3c8c5311f9e2e645e1868911791e2e25685030e5e15ec31e87230e9e45fc469860b2b462d722a5c4ad0c7a4d6454e44938b2e124a256c74b2bbe1d2c25684e1879a448a137c68d04dd12b6aee84e103ce12b2270cbb10e96448c9ac8b6d152e13845de859d16ae0d2c2a544e1895a00643b085830da62e8c16c84e10456374c25890dc89c30c8416c849709fe1d1418a8319025a04fc270859110260d642b282a90e3618ba369c7610a6e129450390011eca1b261d481228cb3060c80244ada6b212b22a4c5970e461522327c5790aee362a304c69b29f51526acd8549116912b65e384ad268212b454b860919c60d1c2bd87232b4620dc32795031a61193ead2810726863b3c27c91651ba9182654b857b0e4613745ab83470c12299c5b64609ab4a041c9a18ecf09f245945d14607827605ba2e2c59720ed152636986c92751151e2cb8503261512b62e284ad178e4ff419887230c1215242a38abd1592181c555454785b2151a2a4c6370e4634b4622860719bd151e3af87450bf2151c39084a50a9118263918ce31a622c3c6249503106e341c6d844ad978e12b42e28bc70e961e2c349875f05b2577454b92f10bf2151c2a445c58b8a18245e3864f2b4a041c5928ba316ae0d143438ece8c9f588c6718b0f1baa312439585091392184e3468db08c1317145e384ad8ebe006416c95a112fa5694aee8a97041e1d142fc84ad21c21522303c687055a58022e2cbc717462db45ab850914f115265ab8bb11d3e2ef22a0c2d91fb60c8446f82e889bb19ec5e944ad9452502210fc4ad2921066e566879082eb11c45314017a24600bc6bd8c79197a1c940ba801715ba0d1c0cd8d750af6087c1488d6b143e4b5460b868b11950a461a395610b2a05dc70788f2843f448c0178d7b18f232f40ba801715ba066c6ba8d5705aa15246b5857b068e1c9439b821f182e150473488cb24aa358c9338591095648a4a4e8d4902e248d42e1421f8e4a352434496050d3655f20cdcd7b197a087c56e819b1ad6287c60b868b094a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac63a41cba19e37b209bc009003204dc0e58219005215020e5c0090d2a04dc24381cb1e7a10443c2848125920da41639293269211fc743448780121a54679813688ff0eac667436980121a5409b897d2b4a568410981111a7d05265a78345163904de0e580090d2a006409b85892aae09a40a4954f0246280a18ec1232ad10c5e0618463248e454a0a4c1cb0f0a002434a814925921bd400c81372aae337c8c8426980360ed41348cb48293072c3a5800901d2119434a81372aae162400c8149062e0e4c30b871b0bee048c26a43178e460a9c5458b7714c62c62134d5570032185c38d87150e1e152a0a4c47f090e1a54aab80190be2336406383d70946145c0a4419b833618ec1344231916a58943408b1a826f04dc0048217026e002434a861f0c32539c38e80531f4d04de004912d00120c5c2fa92eb07261a54735874b01d2072c3c2953700520da41c28723026e3f94376846508fe0a9c36280c103ce061c52a831c826f002418b85f525d60e4c01586951cd6072c3c2874b01d254dc1188369070a1c8c09b83210626079c40e92cf08ca204c52a82a7063b58cc36442a78e4618ec5938a9914c62e5209bc74b001203a465781cb2a6e1a5418b831d0bea4bac1c983690f0a0a6c658878500121a54391801906a256948c7810708fe4f3443382a709861d8c09b8a8e862f002450f83172ada18542e443178012072ca9b8a1f062e006464f8dc886d3066c31d826915310c76483863b0a0a2eca18bc6950f0a17dc11885f30e1e1c7418b831d06d2542c7f243698f0a0da414d8cb1858e207424392ce995f050c00481cb0f0a1a548c48d430dea1bac10587470d2a185c7438dc9195e1e64658953109f232e26a1c69508fe0f6489f8ef8822f045caf44cf58a1213fc6cb41cb99ea00246a181ca8f43486c3d0424d849a0a5c9b44d3f803234fa6a1c69500320c846a1821b042633e497583ab2b69350e190861905da33e269fca0b1d8a185a696c3af284d345e358928495732ae42bb857917152ae655c8ba09a173b549a188d9270630fa153c867116a130c616423184620a9ca0e4cb7875e14c465b4cf9803232bc09d8ec499eb00240e5869519e739b41d59445199f006463a4ccd999a140c6674cd98e8a1adc116862e800b001468b84ff1a1531c661f8509185931b676a934311a64c1c6164a1f8d2a4bac73186188397072c3a5800901d21a54636955719ea3364679872b0e9e236444c8a1f18e13366251951d27c1287e66c8a1f0b0a37c267ac72b09f214743a78cd911b22264638ca8b16f631c45bf4cf399e22dec2818b7e99e314346334cd98e5618ec6338cd917662a642cb91f098db0c846364ceda7860a0a50fccd9143d31b6004801919da04ec6368ec504360bb2636d19f00121a543a581cb070a31b467694ab029e201418890c299df2c6454584c516ed33b600481cb0d2a32bc97594df0c3131b634a853d05b231b266fd5a12b4a04648994cd98c76319c2368b94943f18ec50f8c6699631a5438e8cb099731e1c1b4942129f532deaab80190c2e1c6c2fb90e6995f1c7465746c996ee2e0c5c286c916f932d600c861f0c320ed47624cb18bee0c7415391f30dd932be3878316994344cc2fa8ad2993f04ec8994c758426374a2ddc0192afa269471a8792862f0c642dd831698e3165cab24c6f8bee048a3ccc5f50f3131b6a60912f237d319e31d8bc88b7744bca0d41cb8e9600240748695281651140e5830f80aa17c43a2801929be555ca129501045616ec016911502464d741874b0f8172030c0f541cb8e8a00242f8940b288a015434a801902862c3caab84a30a3a3ba481b950128e2072c1814b0fa3120022181c1430e8a3c44181831c95cf0d241a58aaa924f125c9fa47db8afa2b9a364c67f08124f5a256cc07068a32a2192c5770af2363216fc5311f9e1b2480042b58b2e15dc83b426b803212b2004c2b504d60c94004869b03b61f6c39582de8fb71cac3a587230c661f6c5f88b59172a0d1c2c09260895b1a5c15786f484d709ac395832500121a6c16fcb57294e2db2135c72b064a002434d82b50c662d645b783430ef644743918b0f17e2232a004c2b506b20c94256800909023cf437786790d1e1a5ca9f82ab1cf209ac5ab8bd117a6423c592426b8e4618cc5ca8b5916de2f6459392b3068644d411e883721122044219826a827f1c8c493813f16ae58045b6413f8e961c8c31994830fb62d64b1d8b6e801312b400486ef05564d6415a8359064a04fc5e382df0e8e050c2928c6d16ae2db46d5950285bf04fc6348bb116ae39245b6413f8e961c8c31994830fb62d645b78bf12c7500269ac813f056a0d642568465064a00643958c6b178e4e8c5d88747028614946368c671dd20b7c00486d298db16442ca878d177931ae3a587230c66520c3ed8bf116b22dbc1a38a66827f4d6409f4c678c9e319a634cc69178e165c5d84c69a906165c3e44c6798ce520c62b8d8e98cf2f1c6c78c5b8a122e8a62bc63329062fbe2848ba48c9f2c3c3278bc6827f04fc25682b506b2121419281ea94ab295445b8347069a2fba60bc56b083a0ba45fbc02b003e087209fc321027d0b7e1fb9350827f04fc06082b5062608c416f80c1046207dc1744bf18c661a245ca4ad78b02362a192c1e706492b56391863329062fc45ac8b27177e) (ReplayFast.packedGroup 6 0x14145748573160514162c085751b3d138628281db09c2190c3d383ef07d21c8c5cc8b2b14c62a723d3c50503b61384611864317321e9c54e8581268514163c4952505a21384321872311720fa428283ef0a1a37ac6208da9233a298c58448b989c2190c6118009168a2f345cc8b2b16ba15e46a6478989c2190c3208bd489c30b44270878903ce00241aa869703da29323c4c4e12a4a1e443208ca115862f1c8be850d1871037606e93c289c313843c882d10d2a555c004850b93320f5c35a881d08a61bba270c78903b61e2416884e10c82142c65047898f220b4445c878895572c042b98ae4917319042c4872313663a6454b8b9317622ef46758c4728fd1e263c886410e461e241f483ef0a1a2c1c61e8a631b451e26004864111721e245558b0d1592501c7b7915c8f1319043c48ae7159f0d3460348b98e462fac6318c9515ce1434a7c8c7a902b15d46ce47898c822c946508bd3152e2f1c34087310f111e4619882d08a17445c8c98ace89c3467427042d18f2254941688b7905a232e43218ba885a332e42858adb182a337c10481db16c20024117881505a24e2240ac13319f21c8c64b88b50ece4a5446988150e6231dc45c8be899bf305465c850b15b61e4400494470726076c67c8c970266353c168922c982b32e42858adb170e2a2c2bf8c1498ef31dc9c49116982b1c8c5ff8b6095b7142c0048adb182a07845998731170a2c645bf8b4b0a1215dc1a2961c982b142c60a8723041232e41178cee982b0cac6a4879095b7002465c850b18ee1e446a18731182a33e456d81e1182a33e49c48d730aee48cc65d4adb8436084c00c8adb19e60d347ba8cdf1ac1350e65c850b0f22351c2be94470726305467c8d4315b607846a7cc1519f24e2491683451975350e2be8d7f0e460d342e1922d080e102427f93891ad21f8c6b0450b8c8632e45958b5d068a142c2be8b988a1732e400486430f222d143988d430a164a526a6c73124653526a23801905d20bc402995189a8719e488992f88f4f2a741a68b2a85a31d2c168938b1a26303c15687a7244d33e667c8d7f0d0230526a0c009166533e633d8687182533ce2bf857d15d12666a2282132816015400c85f10e862f6c1aa81ed0e4212bc4cc4bb5a45a4b7c58f8681176933ae1a6834b162d337e1e9832b2b69336616a9290999f4ca43754cb9aa6e1e425e5cbcb16b62a6c1488bc0996314142858dc097df0d0c1a48bf8959f2c945e9848322f927be11e89ee8f231d2c8918bef159e1e42657c74b0c82005a650c009167d2b3e00c957d159e26925f7c74b001200bc391864117de2e8c5e98b2516ae0b5492f8c9f8afa2e4a3c8cac300121d2c017879122fa2fbc61cc34326e930263c3896f06e92fbe0048b330c822cfa5edc01914fb0f4ca86496f83a2463a483c0f32a8d1aee11583148c2f0d241a18b148a9333ac58d867f181103e607c86372b2e2f7a07cc0f91c5219fc6db431d8af215bc6a086431b3d04de2bd854881f319ec3428db4801349a40044091a22a0c72004c13701f20c3c048800912560c8429b84390c2e1a4435e85a709aa436230bc0f9001224ac10d8213026e0c3c00c8d3f0052374a303c57d1b3d08be1178643163207fc5c2422f98722caa07cc00905b20064190892b0426086c07c876b21a20e2cada40f9801217c4495821b04260c84048861701f214dc69f83fb0222181a07cc0090be2185c1c987451256084c16c8019043643849ac9525012208bc07c86430d762de458c8a8b16fa241c343834d27e108be4b788ff045a079ca6a40f9801217c430b83930e8a24ac10982d90032086c87093590642549409b8b2b153a2f0c5c38ba90afe0d3424c822f1fae444c3af80f889ab135434f924e943f2e9431b8ba88d93404c927877a8b4f150431b8ba509fe2eca2a0cba909fe2eda28fc51f0fc6169c20e43699716160454743418afa2a3215acb6316ca3b945b3422f8c86142c5d44091826e002400c8091061e1fac190919f001204dc048830f12560ad41178369020e150431b8bc9174a3eb45d942b5826e0244187800900320ad427c8a03075e0d048e4840508a6287c16c86c928e9287e30d861f0e364612501c8df0c6e2fbc5e448dfa19a2f3215ac13701220c3c0048019056a1fae1d785c90426086c87145178a2e2dca364c5191eaa472408c8ca08b93006430d898d0bea31ba2a5c69914f915062a08ba886d3086c10982d900321d1c18c814719421dac69f42b5801224ac09b8091061e00641b48091125610e439583210012086c10b82d9026e152c33c82b505d6052408385410c6e2f2484a8bb28a832f347d68bb68a2f18dc5b744d58a2e2f7a15ac3250e4622d42a088f30c6e13545e482b51765152e67c86168a832f345d488df176d145e31b8bd889ab2e849438b9c89872f645ca8bbf1792369c5d24487803244ca192c47f0c6e0c945e4447f979a15dc5d4437f816e0dfa187c30f0e965342187c6430c762f6a181c345162d0246004809106060eac00c8c7512550c0e00485f10c36024400c83c718e90246004952500121d1400c80910ed624ac16c801518e9024600485f10e8a04dc00c92f90c2e015418180c501720b2c0c782d926b231d41c380910fd607b2181c00925f217c430b830326b20c3a181c01907a60154a8083b9206e0c0c9a28ee886d3)) (q (ReplayFast.packedGroup 6 0x364340d13d242a490a325c345194d131e0eb80450b1a04cc094948b0e56192c3a788db107e234488e88d310521dec340869b0c2e0d8c15584c68e0704a413082eb0d6b0ec41d4950c83af01140ed81d7118604ca0ebc04503b6075c3b2864b0d463b5446988db105220fc1b286808d470f34099468180122d245b393a3164631842418d2883af01140ed81d6824f0ba417881272a1919368de82ee86e346f4a8682ea83af192c09981d718e21d2c187861716920d144a141d780120114325813300321a04326940b288a26641c983b30756084c395802d1eda1d3c46c88990d4600242df9445133217c40eb8371090a4664377437187961a542f88019018e1adc1b841d783ae4a2c16386b70c5e04bc2e385950b2e30c2351c72b0e9e234c4338723116a2ed46164681839a0112326cc4703361cc494a83038c2e0c0c5a442a7854e0d1444a464b83b201122dfc5bf06920d0c5f245bf98aa0d145f344d78e46232c88e872b0c9a4fac3bd419b8e46066c153889524be0d143818680808b011409984d706d614a62948b088a871d942df44d785a201121b5d097172215ec54642318afe15f4572404586d62954022836b09ae002400c899902660f2cabc869504621a6c35b8543018e03942084231808a0dac26b8009133204cc1e5940b075610741c995790d2a3cf466785b90ee21a8c2b3880f0461135e004899902661a54abc91ff0822135c34d8543901e53ea26bc6950be20dc62a186ee86d70114099944528160ecc1d5832b06d508c6391934318da3b546168499092e234c6f0823115f10dae10990ee83cb07946014369a22e236c41f836b182107a6630878f18b9079665284831a2101160f48723008a0da45448e3b06922a0a022c133003201141b884810f0a104429b86ef0ee61ad435b909903c90dc602281e919d604cc1b88125188e2fa4263c5310da61bbc1fb84d686e333ac0998c47061f230c9a1425d824a5612022c1e914aa22f40f491ff06e201141b481e915b61cc43918a55150e4a5445a82d509f2208447992a702622a42022c133130e192c02281e914aa2cbc12e4045803212042948589061e1044377804502ba04643b584050c525464263932c84bb00241aa813304ba42045568c4705aa1cac39188b511964d0c91e882111e64b5409883cd17592c26092830e8c9707a4004835514aa192c34d8c4717b1192e0f4953f21022ab452a82ab130e431c3258c470e46232c326923d25aa2da2325c723162a2d2489a868b0c963382556caad1129261e4c381e914aa2cbc0998b0909021044377867917d31a6c5ecc7230e564982597d52d07b60ba2584c72b00120d5412e868105aa311c3958723252a13e4953880e84bb1c8c58a8b492136420412e8a6716a9261e0f4898714aa22f2556c19b047a0a9a45ec133090222f42c88c4724a5261e00481e906aa54fc52a82ab02661cac1e69081130e203c9a1874f0c96236c41f83631bba34ba340c0090e96066c1538681167a4a520f4c32b03d10da6a038aac83d30cc43c3813300320da42408b0906ea1bbc0f486b504412c261b48b0902650da6099836911862cbc26f8a86965f0da456d8b0d988e489256dc00915090da61988369069a0d1c58a4369988e0da40998723003222d44698adb09022c2420886ef0ee61ad435b949309021e1c84c9238961300641e58af383aa463a474c73111d12b6e1b4873111d204ca561c1212a1923a694a88c3879a203a1b4c33106d122560048b2e86d3311c099819b054e13841a681ff00121c8c1b48daf098a08f462c4369869a1c8c470886d04120cac1b4478f8a124d0a270c00916690da600482f1020e12fc1e68b3886af0024a7092f686831b4c3c78e350de90c3e7e784810f0a230c2c4909906ae23a2168c3690afe0d02153c009162507fe0048b36833700245a1413382660c3c099874b09c204cc0cd8a8b054e2c641a68b770b022e1456d81ff1a820a9c58c87230ece20c45b092ff169507fe0cd8b8502660a9c168872316321a541958915041207fc677419b82660a9c0cd874b09c10a9e00c8359042e553cafb8dc90e3a17d47d38053022200b20cdc63b0266066c54c85811729066e0cd863b0266002415383310fb72c9c5ca8b4116de1a348ae419b8c7604cc44a819b0fb62bca44acac311292c06346867f18991e666da879918f92b0e31d81330e4650fc5938a99172a0a9c56183990d1a170caaa8fd7080e2efc24b87e31765225631d8133287e319c5938a99172a2b0c346889495872c9c1a68a9893df00a4ada4799984234044f78cc68f232f645a08b2716b227bc5b742a787de0fa415346598e461d3c11888d28a1704f43cc44e181d20d62260c1b1063b33b414042d182660d62117c577252904ce004874b09c204cca92801682b70364141413389c20b44004874b0032142c00b8cf90f2208bc2c6812911722c049c084f918760b8c8998d4102b61964398852d063a04cc94a422f89c22b0c270850b0f221c8c67c84c11a82232c9338b61045e2ffc8888cba960f162474c4b0384264452580c01929de511a18ec31d253a359245cc58d02524e0477f94cb09a1142e168800911721a54aab87910a152ba60c68fce95b72b6c606867f18252b6e340868d1a892b0e545858116ed22e62708789801200be3a5802e89c31384a9287888f4f) (q (ReplayFast.packedGroup 6 0xea42a394ea80d301a40cd81170d2e04cc11989a5027e43e43c28f3d09860b0c18b413f8266045c0cd80690d2e08cc4d282190e5a3a643b886f5055604fa119c19b066204cc08b80690902086432c835703fe0d0c256413f86ae04fa0e6c3af1b9101a60998117033608cc034820f042a00648ac811704660064099819b057601a410a820f222a0b8c0e6876d016101a600c83db078e01a4a8642bb8d2e002400c87690dde1bac15d8771098208941ed8547841e131e88a81cc87b704941774069876214c403484048467066c08b8133003208cc2c6812907ee3c2a119c117026612140cd869700120f6c15d86e50dd20f343b484c10b9a024c11985fb199e1c44ad944c18e3e1c4c92b8f6a87b7121434b831d053e0f6c2e68093050e083ca7a85fb0e861b4c260870f0bf513061fe862f265252ca0e6c53109a214c471f81228337066c08b86970266073426089a5043219640ff834306ae131c98c91c31e79131e55c811f9332047a260c117061e04cc24081cd1572045c10c89990cb207fc1a1811f06af2fc45c9867f17a5073609983cb0336076c0cd8117039a0aec00c9390839b073409983570ddd07360cd81d90266120408b819b032209541f0800906aa13040e682bb079a4aa41ff880f07fa3ee446b8f44839b045c099848104aa073446184850032031c35b800906aa0ff41e686dd214907360e6819a8983045c099801928d60b6c67383c7011e54321b4c4ff1915066e099819b090a045c16190f9017202dc37786c506af230c304419b822e04cc0cd8219803208620cdc1170d2e04cc0cd83cb0e5611f44d2865906ae266479e869b294e07fa1abc1170266066c1e5847d134a1964395874f11b620fc1ab82ab256607fa1abc47d0d2e1cac3a788d1223a43e437a86ef098e1dc434d845d0a8e30441b4881906ad09a634b8ced1fd1066e08b813300320864260872b022e1a5c0998019061e066c87c84c3055e1c5c2d4859105a204cc08b86971e7a1a6c87c82ab0ef623cc47a88fb10fe235441f8ed50f322d9c27f82688f330d9495984e0833713040cd872d86d24e8c263419b8982045c187880f0012045c12a813306aa066ca7d869b0dbb0aac36386ef07fa4ca41ff90ed21be1b747288f4483371cb454a819b068e0d2c5a4472da746066c340cb67158a13861a58a86861f0cac2dd419b901e23bc395874f11b620fc099819b06c60c3c5b3859710e1130608b81330032130410cc219042e185c26bc11105dd130609981170d2e13041e684c31332196453c81fe898712043c292ce89831a5c160957d079a1302256c7230cb2131c6358a67152d0da63e48bb085cf1214560426992423442118c2d523a907a65f784ac83cb08c417341d7a7a621d20cdc363112d047e00492950e021cc43968c8709c24fd464c41178266079408f819b0d2a00642c69581075e09a438d81171d89066e08f81e50d2a075c099819b1e7a10440f095308337047c0f2869503ae1cac0998019023a2ae430b930d28ba0bbc1098d3f00523db40f48c71101e12bc09e819b029305242848b6b06862d520cdc19b101e13e439188b524a62084479859106d2271c26b84c283d3079408f81330032185c00481d728ba2ae4395874f11a2447440f81e90b7e1f6c1b4c77b0d4a188cabf8b5a83d300240eb872b03ca0064099811f0c2e1d3c468911d261a1a5408e82ef042634fc0148f6d28ba2ae41b4934308ca30fc0f4878b0ef61a945e046178e3a0b6c16e854394164baa0cdc0090e962cf208fc1e503b607940cd854309f216340999427023e500ca288681016a554a2a1c1e50336075c2a1800906aa04cc8ce85311cba16c463490ea8a8707640f245298252522a0ffcb570c662d620cdc1d703ca076c0ec84c71332196430b819b0a862c320cdc1ff0aee066a0f2c13303ae07943c284810a523f9434a8f3d03ce54c2294c1e5026614a4168879903ae196445b8c470f211e660f381e485cf2b5c57842a795ce2b3c56441e583ca075c09982a709f20b9c1988659116e0cc432c8c4706d61e463918e3a8cb32db4206c63316dd0b9e00c86952b02555c637840c854f079409982a72b020ebc38d95b2854f07940eb82e70e561d3c468911d098e0a9ca7d88ef2ac2250c2c88c690b0a22f2173c36b0e560b9a261c8731a4e57cc69042e7a6860b9c32c8b970d1a2ca2173ca8d0cfe2a6a0f4cb010f3107961738a5500121c8c3c884c315be31c43b384d7106207a40f2850916d5130e004879105ce075c4cc880f09f22954395872315be31c445a925511e616443bd93b31026130a439cd270a1221ca261c74b167a130c3528bca902712acb148813138d1e461738a55130e2b7c1b4c1d700124d0c2a483690f21261e173846515be295468547918e461e445a1920316250b9e17381d7026600644cc86950656261a4e3d15b22824baa4cccc5718b6131a173c13305ce0cac34a8019130f245410d821313de34fa173cadf03ae1e1c3958133098e261c3b9858f11de53ec634869b0dd60cac29284ab00321194242847d1812547c0e182bf0da6164415e8c1705ce56b24c3c1d7098e2b7c623872b0e9e4d0c46882a7223a23bca7d95610b2231a445e894395aa271a45ec4ab2766158a0e1cec70386225680b82ea898f520c5e341d7808a076c02281d7098e13e40948765a486) (ReplayFast.packedGroup 6 0x277e0ae82f0938f00548b58a50877b567c1c182130779250e6f28942932b3e5c1f38f92930f00cc01880028ca73c947ae86531ea52606029805505e1250e661816505e1230e46183f307ca3cd2204cb9b08122f122dcc63917b9072e0f3832b11ea352c29e89430396358c6ba869f0b2e436486b955f08c616e20e5c9430a7a352c34f90d90396440486949438a7a352c6c18e1f1bf6165c86b8ab1229e434c2368dbc91d30cac4744925818a4992490c73b1cd1247648e8d5f1aaa13ec6b8491d923a4ddc27e8de8923b370c6e748f586564554474c9670e26058417548e3892e425472548c39e720fb486445a78b4e372a45ec5790ae6160457f48b99552160460c48b79a1a13fc68c4571952615c454747db894a1f6c1c18568912f15d42b98ae28207111408148958a12550a43ac07d00f20a12325c7f71129148610b85208abb192c1a1855c90e724941579603018d0e8609283a090e336242818d84904315e465f481599622472409c2171fc64a7c17483ab07665432253c20f13410e862538fe3042e0e847d39381076a5432325c64b18091f6e2528d2326611f2610b83af07411e9e3b08583262d1b9613086e48f3308e4af74795aa1a0ba2130c261254a0eb41ab4717850a4e7c1434703875a5432372d4e50252468c13046dd86860d245f9460998020d1465145219fc61a6430c871d261a544223fc60915c10e8651d847f07421c74112435986b23d820aac52102a91b4e0658ee08d8b4a9438146a3a54a22e216fd28305bd189614d909c8c0f00a47b645eb80e63e222e1c72321fd03f618680fc82631cd4098454793be19c201ac035146d14a62c085c28207034c081451789563422087c041021d14162558a1689bf1e14b0c44d581b2536a192c3252a11134e9668f70898715f46d744a79fc6189223fcfe3141d0d5e61d8126864b303c3ca850d18510c0e1818c03068a3292181c34906862fd215ac18d083a030c80b8b7083370e1c07cc053077d01a60cd806901f208be1958f3681f301a407c81d90267137c543834d162901a60cd80f900d204cc15a86990032549410b85170c3e0d2c1d9822f0d890ad618180f8810f42ec043419b83360ad40ec819b01f201a45b9834316b90ad607c8069153a0d1c5ae419b8c7a03e40cd81d916da0d0c5ab419b8c7a2a5c1a38b56822f045c55e834b1951045e1a18347159103e6004819b0c6e03e45a0800901f204cc08b819b09860f3459b8b351dca2ce208bc117062e04ca08bc0f9033618f465040f981f2045c398819b0c7a01a49a08325056a4a52192c0f9064a045c0cd863d06ad0c9603481330e961b22171c58d0a510ad65e385791725045e08b80f9033618f4391858913663a645e98bb1177a127c5c9859d2261045e15a811701f2066c31e8ba309fe1a8a15ac0f903360ad431e8c9f17450ad607c87310da5045e17180f9864a04cc08b95770ee6274c1d794470336130c07c80190dd21e641099115056a13e41b58716864b03e455c8133022e066c26180f911d1045e0998117062f32dc29881250ee63d0208bc19b00d2130c07c8731064903e607c8133022e046600c83af132a4aec2e48119094e44ca08bc1db022d08beaa785eb1416283a08bc069022e1b1450f95e111e613549c9419b80d212b40cd83170a0a01a49a08bcd0e6208bc8ce8bb726462e62117cbcd11be08bc5d4419b862e1cc428280690266006407c84d30a8e11fc0cd83cd1b89151e28280690649134e29888b8864b0c945019294862f1cc4282806902661c8c26985470dca09743d39341116a234c3a783cd062d151e17184d38a0a134c2a3872301f201a43628505179a15ec45a88d30e62280c3a745a78ae2181a282c505160e169a364c3cd2bbd169e0ed80690e561d2c08b95df022e01a407c8a1f0d8a15fc39186dd1196447403486c88a0b076c2d387c900d21d2c3918b73153a577c08b89b32682141485847c9826614dc8b287c88b4f1cac0ed80690e4603e426981170b4e1b1450f874f0afe4a6a3e4c0690e96078408b95de8f3304a475c95e904362c0a26eca7b1d4e29ba0cdc0f9252a01a40998009079a066a269c06902660ebc2e482130436006488a92bb11c6002415a8519033613e407c9294856b0ebc2698ee70bea048a07cc06901f2549461141178c4201a409980090e46151c08b95251846079c1e682d10ece20c415a84dd166e2e9c58e92ff169d1376391876710621e947ba8b3924222d4208bc1170c7a2e8c54b84dd0afe3dd4351c6a31761045e034854703ce045c03484ad0c421c8c5b993410ece1e944188ba924222d722a3c133079a151a3b4c01921e11cb6391885d11aa4bf494a87311671151e0348547101e54946118adf0e2f1c8c42e800911aa4bf488b8b388dd3086c4c0454795be0024372863d178e2f4c5d18b3f0a12151a372cadf00d212b439888df0da71b4c94a46dd80d22f7a369c06926811b1654e8637153117ee555858110290da62fd8369190517ee2848503190117362e685fb151918262b78ae28bf715cc54945cd8b0215d45c7411799e6045a2a3c7312c39130e33d9598895b00245a243579762140c5e34317979a140c5db42e380d2577215dcdd509fe37ca119c72f0e6232320cdc72f0e62323a08bcd910b022bd2034c1330032045c0cd8069027f16340948f0b0762)))) (q (q (ReplayFast.packedGroup 6 0xf461cd839d1b25099e82a8fb921be099c21b8611183d0f3eb1f898e877b14cc26883758ee21d621b8d4a924c10d762b2856b0ee64ed49dd841c86830d341a48aca85971a0ca4f42c58d0a1a0c6d942b98af6366a146c68f1ee619ba13fc419031909a65118a3914d213ec52442238bfe0e148b586c2841b4d8c2b24203882e20620f1c39f0a51072e0e586870d0a1a0c60f41cb8396184c62441cb8d121a2c6124011865600446f289df0023076400841c3824e083c10a83708023079c195837d0021021e4ac88e8808b1e1c1a040158992291455f4011802a568400884390022005416c897d2b4a5684a4388ff022207dc88f40158022465c00a832b039601141758203010e14f4a684045808a072c00a8331091200440f1805105ca3fb4088820d243a50c40e18ec509d2450c48e8f0107a10836008820f253200941e781d10571078e19582e904061c7489180870c35072e0228015065600443a181cb05e20bac945871d0c5e118414e80e503a20b2c06396450d81072e02280150022072c2f881e300a20b941098217243a087a0f1c1cb06620044a2383d32ad9072e1988017076e00542448a0e838750c45fb83d8808b0054244832b0386072c02294d083970cac0e182eb05e20cc400a80110396086c5ed41cb89120edc1de41c3802a0cac8918f37000e005419881c30242072c89182e5022212240088ec529a213a448e41cb86560ba4101871d2a1a448c1c0861a83870cc400a848906560044088812103860b940e58007042e005c0b0891c8397524489b801709c624720e1c12105d20b6c0e195b500fa01e413f800683870f4c00840458fd2016a00ac011232e1e1c0088015058201143a3836d114d011600a82c10656004400380450662070c22f83cf03960bc417582dd010e44cc1de41cb829a058409081112ada56b48b582e904260af400b41c3802a0b04003896e810f2604a8c4045802a0b14195801128d21b9c24594ff08a20cc42c7864b2c510056195801106620114ad095a512fa0b6447f81430e8e083400a927b1542502cadf40458f0e0cac1988375037a0d7449282a911da1bc434a83b706561e1c1ba81e30022249447681bd06ba0aa43788695002e1a3c1508269012e0a9414481c306621b1c26c835f008a021c0ab81cb09ca4ecc14687fb0446265487d85b923be40522dccfcb143e3fdc7fd86a71fe1072e3b981cb0f2e27ba0e5c68f2765021e043816f09e64ecc2dc8987039516e640d8efd1eb23d6c7a98f4d1e1e1a9c781404591da1e1c378869503c609a404b868f0ee61b1c1af8161029a4ecc2828797002e4ecc0438fc10b721fec0228f3a8b73206c32985b89037206c192428d930e273414681ca943f40441f3900e93df3bcc02d40158e8e0c640fb8a29002a189ca154045808a0a3415b879f13de0fac1f890c893df3ce41f18f071e9e11149254087810e27bc1f583f1215527be79783e31e55021e0438f3093933e9c10b871d2bed259eab682ee8dcf1b9c2444943870245c248ece67057b0af41fa83e907de3d2a40dc81b07c63c7c795825b1ded23a63af85f9043d227e34786f4843f310c10f802c90373cbc77d825b1e45201e076930e900b06fc93a47e98fd211b42398b988fd32f342378b908023076400847058e0a0edcb178e31025246ac93f84d087cb165c5bf42bd857a0f941f68f588e0b16341db40118662004233ec6af1f8a4af4af6462d83da482c8e893c28a7b12244614223844641e21e8c06913dd0ef6461801684473c6c1f39072808b011478c83eb20e101161f883e31e290046008832b100d00461de8011008a470411193490e26227c1ac4045877a011408881210656004434781e303a216ec1e880630046588410e43d1870a01f499984692a690ef61de801107a24d2489143d1877a088a07fc0ff0ce10ef619588f52c2600440e8862d00a204441e88f3704263a1c1de870b1e02104e151824a87a323d489143858ce219cc03f846886271a1c4e442bda1e60fcc7a64223865a1c144b34087a15a42da008c32b100e021c00881e306560ba416d804502425684b0a95b50e3a479c389931f0e321c7c1ac83d1181257f41108f6a8023021c008804586560bac389931f03a2079c29e862c80230cac043878700a204440e881e303ce05840a687e91a9620142dd804506ea4864189864b2c2a463c00895e506b21a548579133070a45842c784130ad500463c3832b06ea0c4cb0a918f057a00441e895b522663d14a2190cb002d0116043832b03c605840e887e903ce041c3c3836d008a206c1ac40458b760db46a58787103601141118bcf17ae2eac5dc8be10cfa238a40dc69517d9201e6f289de8c5b467c51b425fa0923e4412f90568b732f2c5a141cb81a20adc40d805e810f079c2dc862d0396247429e832b13be18b4403818f00d202dc05c80e31c5e1b04043462d8656250a2dcc1cb0656079c50f88f5065623a40e585b903a228dc172805102222a1c1098489170a18b4a588a9a8c5b17c448e8805138e18b43148a9b070245aca9e4a9b80d236ec6ec94c31c392a1e47a81cb1c4516e60e588f5150e01a471785b91b012a1ead28111039623d416c897d11d2247440287451c46084c4e34a37aad605ba50fd1c10e26259c50bc06917c1283e19588c291d323a4b0941cb80d2072a4f7d3391b05) (ReplayFast.packedGroup 6 0x1d9c41f87a5106203e4017409989b2026207cc72b14aa0264a818b3081330b5417d82fd0c46071a017cb5703fe19041e6802e808b011404c80f902ce00540a881e7124d061e2c1856482cf054400a8ed90b8652a4930869b24aa164452285fd04ce054400a8ed9073a059a07cc3310132011407c82d30e3e061c55589b32809061e76c94a9002a0494ab481870e4a32746728d3325a2209a0c3c76724aa2af441885911c024b0419d409981f20b7416d871d01320044505861a813301140c3815101f21c748d480990c2e0d5438e815101321a5430e89fd051a5114a5480150ece2384930883110da072c2dc8483132a1b720e5c71d0d2a187416d82d303950a36393899d1ca9072e00a876724c220c434d958b033608e48ed83391579059e5dc8bab171213f4556409986aa005416490a102ce3ac489a80990d8234f20c3c0f90e3a1c7c330861d0ee64822022c1cb030e3e9409080f905b6270c008818d0e3a1da419580692bbe1e1c146868f1356106420a804515e6163a0c3c0f9031a072c1a9871d05de01a452a8387078e0f2c16880690e561c8c16e871d0e321c7c92a92610b221a6c7b584c1053e03043389149030e1dcc2b243878cfa448a1b8c68f0d5e3cf21a9c2ef00d22954aee86590f2215b44f98ade85df386c592868d1725072e0c680f90e3a1c4c38c871f024a55a40e5801705de190456042ef90160d4a0e5c71f150d06369a4806882cf0b24850896f1d6244d47d18c0b031a341207cc4d701f104ae0db87e081f304ac17783db01f247040e58151148a52a476c85c306aa054400a837124aa1a6c2c885fd02ce099e29b848109bd059e1db839d217a059c0b183b7002e0e7486f83f51e7d072e1aa8151002a51149a482c9214225bc7588767106244d424140f987b60bbc095812126560b448e08069020e4d24afc81cb1f8a1abc347835514aa1cac1c389b91e7a0ba420c816701f2099c50f438780d219f40e5c72314aa072c42e88690e564a543918541097e18f48a68b6c8337562c780824b018a4a120c6c085159504ae3a4838705de04ac0c6819b2382311c52a84c9092e01a42c181510d79066e1778749070e04ac0c68121096a12c40cd46bd97ba2d7c3cb8b468bfb054452a892683370ba43a487610336059c0b1844f06b1099e5078266831b47043a4838705de0d549a480690d7a55140908ada82571d8409585fd08d2063235ec2c90d7a428470290a8896b1d7c8fe4387870e0bbc3a483db2bbe04844f7875f08d212d21c3c2ef0e9204941c389ef80d227ba1c3c75f070d12d639084b5241e48dc1464ae1816a5192309c6d729ba01343094547848e151a1c3c6910be60e1a56dcec521c12b5e349808687231dc41c84ad58a3a3d22567ca9f173602145964a678696299a522cb2d17562f8c5228b7493870444090802c8ce757044e18672897f2c7c25f8b1c892f01a48268a0f092e2d7a36bca2d0dad089e2c38183044d125e5a38b9b17ae2ee45d58be105aa0e7c24b4ac5a54a04a478583b10752129c0164ac196ae2c945c98bc717620d149914abf812a485455f48738d2e21ca474c8e90d0a368a55fc04d1d712916393914c910329144408bd4957b1cec6568abf14ce3372557ca95068e2d52270c34309c122063428880955b2ee46df8baa904f2c4464e8e09066205dc4138d3295572aac582857315d52aae2c085751b411ba637490f0924f283c4934aa98656393254dcdf51bad2a1e35a95b2948b1a244404a3791ca4c9a514cc33010a3662511c2130a85287e50792949087210c595868d173115c62b885750afe2e7a4f7c01513de2cb2507c80f179e2ee427d8baa924f2f5c5dc8b9b124e2eaa2a1cec50a8527be5e28a9f0aea2f145f08a9f17722d1c5af8cd91735277e1d795b292e73a1c034496f92de309c3428c5290871a1c3428b1a8e7725cc56583471959125e39d84970bd2210a1c3c3870c390aa615488a0873b0e7490349cd8e4a394a4cac995230237e46488c3325fe33520c6c2b5246e063202dc46f00b526766178d93010a2bda4cacc891bb230bc97f8cd0930f091c1e8497386960d0c55f45ff8ce219cc2ff841a92df1a343438dbc91d3385c3448da882470eb40914387870e4c12453c0630ce122869cd94410ac91d361c2807d08d21d34016427fa5063f3c13f81229037118c6814819999a13fc2848cd28ff70aaca10479785aa1cdc392876724aa26744188591092a4f5491447038d121d9a373c6890d163072264c5c300d231447128db31bae388464e8d3318961a942be8739069249821a0c3410992302a36ecd810d4a35f2264c34109911b060348d3b18ca120c34f873726bd18461a188b50ece20dc41893be890701a469d8c651816120c65646098c221822353d1772bca1baa111c601044519861da87028ca72c3c9c3422388d2088c03e83848b7316e4665464b92e643542b24613a9ba025405a91c48c230d141a48cac86b703141ad460997fa0d0c60545b99a0a31fc61392ff1b7512e6389928c88731d8496242c5858a10e471341c5919207147eb88a10971088e35e84690cd2198405e82228a7b1b7430444e98cd60942271d60b2c123862264c34b155d10de21b86890d1630621e1c3890786340a21cc6830d1236f21e8d61f05010e761e8839d1bad10de615868d1b150e761cc839d1b65)) (q (ReplayFast.packedGroup 6 0x1ac60fc8707049a09e43c3807d23221bbc35893908e0f23b4062917284f307e412591752a5a1acc13c46ff8e0e1e2c37f470b8e4e29b2258c70b096245ca06ec69705820a0c7f480dd264d1da639393ec8ec70d540f6474d8e7e1d6a066c0cd1fa108a690d82290f411d1e221842511b91b7642092f4859f030405a82ce8d93091414246c1a3b6107235ecb8716c238e45c1468181ca0b3a30ec0b50fed14b6063837b037a1f0222bc4570d850f3e1e78a7e828f467c0288213028e2b4a270ced3256e0a0a108c21109c24aea19cc70f0671051e38d87150bea1d1ca8081470059084634c85f704221872270c71b26e644520adc15b0639133e3a384e0812316242968091222a0eb4267467d8ebe1a44a5f44e9847619a427495168cc316444554659a0fa23e20fbc1f70f4117ee00883cd1541151e3498419061e087a28fc68f00c61baa282c5972761138e5b2857716d5071639281c489c30b84aae42b9917a0ae223fccf510e10ae623f851f05711056123821e87631a4ca138e5d28060ec438d854722290f2e3af91b0871f1d7c1c78fc48787018c51b4387878a24ea1b8c35906d717e433e430f903619ba13fc1d9022d08ce1cf93b726f1087e2c394c7079508061e383c283cb07945e141ffa3822b0c7d241e585222d7208bc60503ca045c320863317222ddc5ca83cd27462e32098d1750dd9045e0f286890c7a18cc32081ff01321d2c1008215041e01a408b81310bf20e1c3b48ad7155e4e8c340420194aa045a0ffc1e5013207fc107821506621d2c00880690ebe18f400c82011daa234c433830f2bbe2ea42fc876905ea087c5db420180d21d2c4cc8a0f0ed22b5a0ffc13300220cc40f2836b0d121d2c9a18999079a283a0f2c1e500d218f4319864117322ddc1b88b9483cb1a240f3863d0c66190408b80690e9604c42fc838706e22dcc1a58a9c826319641a58a98822f01a435e86dd0e9902660c684e117260024270818d022e04c49fe8099005e1c8c9a188b509f2075c46988f3024a10548d78fcf135d045e129818d09c2045a098c00909c2063409881e5136617ea098c18d09c200bc04c86c10cc207fc39188b511e63dd45598af1026246bc4d982d5154507fe3308afa82631c8c9a18131119502664958098838f101c11c867481331a1401781c70132063427082330ec609fc0ff874f09f2075c09283651f9e20d44d7937c83ff1d8c75e409989c201a43af818d013208cc33c82010e9e13e427181ff057604948ee41ff8cf21d8c52681fe89c7323464d84ff149a3212100c67911a6234446d8829223a20fc3be84e3277e338c3c2820089c7323464d859d0f4e324a20acc8d14e23252098d11d103e04c213fcc8d27463252100c6790ec6234446d911d107e1dec3fd836283ff205479e83650d3656720e3c25300d21d7c0c6802f09c21a1433c8d191a62071c52693a31a49071e129818d09c21a14698802f1a322b2433c8d0d116e45fc9d194fb0732349434d8f3d19ed00be034802f125613840c681ff038e2c1c9fe41ff831a13840f281c784a606342708117038d00be1009249031a13843608763040200bc5838a9706ca20d488e88391046235441b88290e56141420a8ed50ef613e434d903504fe26e40ff92292afe05dc3118e02840308043b186c109c206341b2874b1072235476a84e3079a2662100c92b0cf21d2c0c6809904021b24891420184021e144dc835909023cf40e986b104d5026600c8098840308042fc83cd070d0806aef820106b100be3a592bf005d1416270818d192a31644008c930d26147425185851f9e400428288330226261ca9546c184a606342708b6c8097012c38b44e18d82138412986c115120d1c5a4478b8472443a360c0690d8218f4319864117322e545bb83cd06e22e349d18b908d831a2431e86330c82094c03486dd031a1d3436046dd8b021b723a6c6610dbb2a7454c8a8b06e20f3454a932315211b0603486bd8cb22dcc5b083cd06e22d9c9918b6a8cc31c8c858464d8e361592325c68f01820a8445345fd9b461a3461e45b9917215f42bf8aa68adf161c325447f917a11fa2a0c5850fb5129e00e84a689631a4425842018f0a080228fc56f112d142e89c9002826f1cd409b408b868e022a27ec34313c5135e255851e813f027c9c844c985ca48fa260d1c72ba512fe2f8850a896b1a8c76043cb87964812258c0c51181120e39a8e8c806b0fb401a425384a606343a5832b090616ecaef4497abe64f7c3c5448380223e948e081210ed1105688e876311d21a146878c9b25aa326cab08e0684a7568412943cb80f601fc2b34253800e1d2c7d2811d005d080624085832c2d051e0a382008097012c129439d8946147487343538be61a4433a8d172b150cee062882486731c6c38a88c4856b2ba47e7900107060ad2114c22901fd0bf61c18f0085f7160421e42dd827a1d2216dcb1d0d1a2e2a169c6b90e99094e1e88e75016e094a146c32b1025099e38e85f50bee19320e5c7852c91059e51d8ec481331d2c0174045ac4201a2017c045031a00bc008813302ce0bbc0e38633039602641e68b4081331c8c3b388310f4a1cac04c926083970f340ff41c78e461d9c41887a50e562d5c59f8a97013258120b3c33105a103e6662868d17f100be017856d1d320b42017c72b14aa1c8c26c82ef24c2) (q (ReplayFast.packedGroup 6 0x1506073906520d2111429e80c9017202dc05980df137e3c4c82d803113ce018229ec0e720ca0fcc28fc0df1e2505660ac8ff48997132c1c0956c89e3243401d825504b6412476b905689d33f9c78944e78e4a1a0c46544e385920cbc84d44b58efe24c2259c7390d424b5a227c00904fd107e196899a882b4354a79802c832b1a4c1438195011e10521b0c73d0ea90d4e2c681291e150c161a98e8684f707b43ba426b8f32562a0d0c2090b910216042868d0ece1fd40d04219a6ca569418f95a103f253b456840f981f257b2105c8812685057e4ac86b881171a6c3c285e304160864045880d237200445b0858b02be2b644358ab682bf0d2c1b28835223a4e4c8eb8c7281170864008820b02be1e142f1858b0d3633ec56e808b1c5631e2045c78502be0864105801119f6178c2c58add0b0635ac190919f020e022c65e421984d609ec182829d23c2101423083810f0a178c2c58f2d01ca1dcc8a981d304320d844888284860b1e144e885e284f71e142f187730dea09ac3c2915301ca079c2028e710702260479b83be84d71e142f1877301be079c0e986f51ce21184135420b8f0a454c1f0820b04f60af66f2815d02d20bc2105c3e1057a51141058dc8857b0f843c291531bca0af20afc7850bc6162c8a9809902be0f846f2827b057b086c48e427b87c20edc15e415f8f0a178c4e880e502be004473881230f11057e07287850bc6162c04c858322a6079c73883050246085413d841f1222276c012815f00d109ee20285e102d2057413d8068886f49ac7f34421a39e05f2082c71b0e3a04121dec0751cf50e46366847886bb14fc2d841dd83ba031a187c0f923cd0c261878562860707b416ec01106a90b1e2f08f0080d7049403583bc85871e0488c4087a6923a1c02a8691042629f404342718e7e2dea103c539065e45e20fbc52b0969072e197922e830b1cfc293875a82cf17c439e9425239a03141eb4139ab0e4a1a091c2170319040e39e931e81f71dfc37640cd8b1627ca035c71f2349018e03f869502464e3c031842108363a1c9a480c50172030c22e83530a3e1bbc1388787058d018e34a938f0246059c377845d0cce107430c86af03ee01ac0318695271e048c0b386ef0cce117420e86af00fe1a5430c92eb00aa3f943bf877113ea27ac2b284f10e9101ae34a812302ce1bbc333861900fe4e3c63a40638246059c3778695271e199c30c806300fe31d2031c1cb0246059c7f287710efe018c07486ef0d2a4e3c22e841d0d5e1d84333861925d6158408087491cd645ec28e865480c7048c0b386ef0d2a4e3c22e841d0d5e3f943bf87610cce1864975856102021d2426c81cb22f649dc324877100fe1b1c1f0820701d6531caf5818501f6018c064821727ba01ac29282c3027203347a3906f1f761f9484640cd819a040a09ccfff1e5238dc09c41039dea3dec0db8138819b03347e68f05201600e408140cd80b206dc09a81391a723d0c78e844501990b0e7dc90a5201a43a484590eb00e20a2c0db893e840f1a54899861882cf1a549c7816722ea1d8410385590dbe562c20e87750f0e085c40e41678d2a01fc8f3861f05860ed40b342c382461a548f386670dd61e1c9c79349083a17dc38e861f040e15840e5917b12ce4d2405c861f0766346c71e87171039081e34a82c30c32081c161c695271e1c6c2f9944907220d72103c123040e1b8c34a938f08ba107455292f11cd61d8436f855725d6015403f82c3004e27ac30b82dd1386556216ec0f305d60c2419782dc858701fc89942078d2a4e3c9759175024601fc37582072b161dc43c380c50172116c2a085651cd612cc2a582c6840f10742f995388397048c34a87850dd6117433392eb03964a12091c1230d2a0c0c10341238d2a081c743838308a21d7c2f99349250a0cd42528123266245c408042a396c238b454541018e42459c080959e840f4ed4a178c4e82473a1c9a4805500fe0e0c2f982a3040e5524881812309ce27aa103c7850ef23a5a091c4511d0e4a1434a85f306060cd47e78e870d2a17cc18183350ebe0ccc1618e8700fe17cc34a8671040e048a181c3f71d0d0a8e74383330ebe0a8c161c6e1215d0a8e06093490be61a54338821722e509e674493b2849b227ca7e41e9a50213da0a4c2c3224d04be5f08bdd08124fda07cc1f9049645d415186ef19b609e43bf84e926661dc4028801b0c264f442e18a2d02e245d40fc824b05461bbc23287850f0e03141268239025e1644a6b84f3079a246419080f90dce10dc0a490a30b7d03e607c85ca825f09e43b884e92666014400d8613145a093400f8055008e54b4227877f27a2170c0b8917503f2092c15186ef08ca1e143c3888d047204bc3738437029207a418188030a7910de21b833d106220a43b388372a06138a21bc4370c9e17f2373c5c3209a3b64304876710620cf2327c33d11262252097c8510b9604bc1e680f98e5203e432786e681f3386c07c46e78dce1c1a394ccab0c6632a2383cbf90c662fea373c5c30ff104beae0812f13ad172e2e18cad209a3b643fc8bfc825f1ca409788190e9e236444c88951042172a227cfc52a0e113a274c4e9049a01f40fc952d1d0e282ca748227227513a60fc917509d21bba126c24d0f0a09e22fec6e70bf91ac694b827d0dd509360fc8707049a1ac435982970ddd) (ReplayFast.packedGroup 6 0x10c42ea906481af00f40c880d70f76022421690630bc214fc0d190150366168206bd16f1dde065a057cfe7019605e2050c1ab1f2100de0a680a1006e419a050c0a107fa035a01bcff5014200dc26c84db01ee41a201bc0a101ae0ffc7fa80af20c2035c1f08f13006e036c3d4922b1dde081206dc0651e2502be05083f701ad02860a680191fea035c83280db20c2058412b83e1015e0284223844308ce11ac055906b20c6416c1fd8f1320a21eac3d8925b0f3e13c415987c31f2105860f5906902c2419401d814d1fea095c223844320d6418c03f88170156416c36c8bcd19d21acc0348bce84af07ac834825709b2117ca6b425783d641a40df80db20c2419406b803b07f6117c789801901a6031c14491df040b1f4c80a41eba0ca11140b090670b82035c0a68ff5040a04841f081ea840b136c0db922b11123ec42d190150a7e27e20f5c0d312ed036e83280db20d211140b090670b8205347fa84db03d606dc80a89f90a7e168c0ae888b1e2649ac9b541eb81b641a40b0906720ca05347fa8fb122de1ebc9b5812182ba3c4a06dc15d029a3fd48328f1326d61ea4915884101b6405477784d9040904467c8803b1ce9039e01d843101c339d47c840d782c2419c06b80e720c2038478983eb0222005c09280d720ce23fc6a54111824a039c06b80e120c2419c78983eb15723a4c090811100224a7c689832520be4534b1e8b871d8a4baa06bc0e720c200ec06b81eb01ee419489482058b6214fc789936b0f52210497a906308b6535a0f5c0d701ce418401d84d924421dfc3c1914f20ca0384789936b0f5248ac2798ff5037e3bbc0f581978346405206bc74b007641a40cb92210e7e1dfc06b81fba2523c4a06bd06920ce035c2e0848920c9035e83384d901ce41841f58513029a21dc7fa878d2456035a0cbd06701ce41840ae814d1e263fd41f584db16f503f6475906481ef1154a6b40e780a6049473340e589b2136c1eb845f20d1038601d912881af3bbc4fc9014819317042d89068816b477c7fa40b3819e228c04440b182ae3fd2055c447088a41acab3906880a310c43df403b816202e405a80b71cbe03947c8905b01c201443dc80b5016e02e472f8f9101be3c4c01d80e720ca1eb44639061250a418a028c0b5016e02e472f8f9101be13a4789403b816214fc02880ab202a03647c881931faa00ec38f85650ee2061c9988713029a058483395ad0eb2283a055c0b100a2064430e405181ce419401d90690a7a03647c880df1e2601442e090670156055c7fa80c92bae02cc80a40c9886e1f9a059c0e520b6037c789853d01ae235a055c03b20d2039c83285c120ce02c40da81b7202a3fd482f830d2169014606c8f9100760144055854080a3032407390650a7a00ec834844501b23e4406f8f1301fa02cc83080b10b46136407b805081fb10dc44540f7807641a405c854a816710c4a42825880a3417c07e8ff48077014483080b3017202dc8c6905b016a397c7c880df1e2602c4389871f0a7a039c8328e951fce1ea4939803b0856418c1c180ad28924054324819711ae064c7ea80f700a600b478682052092095c82b4197816202dc070c25504c6038201dc53d1fce1eac92d80b1016e243401d825501c3096c824905703f6092a028c0b3017202dc8c6905b016a397c7c880df1e2602c4389871f0a7a039c83280c91d2a10c40709015048624340c9825504c63f5482480f700a23c343ee83770c0a0e92070c0b5016e02e472f8f9101ce419421880b3231a416c06f8f130a7a243406bc0b10e261c7c05b825504b6035a06dc9f90a7e157c97a906281af130482b40b18aae035c05980b9051602dc8c6905b01be3c4c05890670a7a039c8328fe7121a1ecc12a826304b6218c82490570f7a3aa4835866b0b7e110c83140d7816602e414580b7231a416c06f8f130b2214f407390651d2610ac21984350862418c8308383286e02b4324901501ae41ac223828f0da23f9c3d4884f0d5a1ccc92a8265032e235a06bc28b01ce4194215906308624184a1b95d122060ccc3318e9520be563415440b189f20a2c2c8853d01ce41949a984e520c202c47c880d701b63c4c82d88e70db21ec418588a520c6570431088ef0c8d02c605c828b26a64184272853d01ce419406484310802416c0708f130a3e0e4483580b12b82418c4bc890a8723111c1c840b1a0c2039c8328431051614f40648e950162440c831844308ee16f4558440185164d4c83080e720ca10c474a80b909ca14f415586d90b92100478985bf0ba2455c185844720c641acae0855b016117268598a51170e18a4377428b81ce419405c80b5016e41a422280df1cbe03947898f9120b60a2c2dfc53d01ce41940648fe70db244aa145c28b016a02dc05c80e720ca41a472f8f910b82419c74a842b0862418c83093b31c82420c83d458b829a3fd228fc86109d314f421b428ba0d2162c27490630516039482d428b87120a3c145906b24ee415a274c0e720ca111429e85bf10c249ac28f905b01b603842748f908a3f14f42e48f911fce147a2e4c53d01ae414478945bf8a7a039c83280c908ee10ac7c880db1316416a2c5c5410aaf03647c8454181ce419483484450a7a032405c80710a823fd402c81b711361f2c42f889108ee10c4215906120c6178429f85a30a97136426d8e4120cd))))) (q (q (q (ReplayFast.packedGroup 6 0x6447058093268e3c4c01c801f01a2107482d869302e6174c9b040518bc215640188fcf1d2a00ec0098f910de641a42289067080e3f540288e0b01264d1c7bc93c31e2600e400f90610132034420e84bb15ee416c3498fd32c4e4792028c013034a3e42009c40700a201b48348f1320ce00c403d90150142004c0c8916302dd02862ea917a80f70e2406580311faa064c51980ab01424182028c03b00a2116483380311faa41940098193202a054c7fa807b01671bcc834407b819e111426d80e480a30ffc028406d9e26032c01c4051871211642f080510919017e83380311faa00ec9d985e11f9e017c1fb83ff20c23a1c78984bb01a2416c1cb90490c1e2e8a02fc5e107121164b0780518d82122a01cd06300720126789906720ca0fc40188fd5006601843d4922b2b223fd40dd87b310c6170422280588073419c0188fd51e2600cc01d84510072122c1f080610f521ebc915884f10f256447fa8f2708a200ec24583e1091e419c0188fd520c209e425d93b30bc23f3c32486c700fe00ec1bd82890d6641ac22686ad0c42570426c89990a2100e62de84510b22419c03f80311faa3c4c019803b00be1ea43d7922b10f256447fa803920c20fac25d850f0a2a13649d985e1071257042fc8009038201b40e986b8807311440188383227650bc7e7803909024bbc19a85f3076d00e601d83f72c19004e0188fd520ca0124009803901de405403d80eb00aa02cc789805120b60fcc36c84ed153a2e1c12a87b707560d5a028c0b300a20954024862520bd03ae00980af009203ac028cf1300623f5401c80ed1fea419446b83f102ae419a01cc01300623f5401c8051014202cc78992c71fcd03ae12a8081007603aca5d825e816702bc00940ad87064c0c2f0405180a2004c0188fd5007241948339063085602b478980af80762612056c3f1015d014683280cf00623f5401c816b1e26014483191e3228d014606b8013a0ca00c47ea803920c2090c12c8f130f721f4400983e300a1004e832906104b21ee43e882431e2600c47ea803900260146833810900623f540768158802709643dc87d1019e12ec72b801300a1012683280cf00623f5401c80f520ce012483083e30976096402887b900260ac2024c0f520ce1b1c83280311faa00e402490630856110c1f780b280930e0407a90670d8e41940188fd5007202b483485c1088a240478985e100920fec98140ad81420e0401d80f7015701fc7f385e1015a14fc05590148223054c7fa40f582d641940188fd500723c4c121906101ea02bc215906301af035c1fc880a81eb41941f98f1281e300c47ea84d909d658447fa40eb9e264124a5a905a81cf00ec71e807f0706070c90a40d787f20e0c26c80311faa0284aff84eb20d23fd40db952722de1ebc7f380d71e250386110905e81af012497940a187c200ec07080d7014103861f0803b20d2039c8e580e081cf0f841c1845922e23fb4405803100763a542f093b3224214fc2ac85f90202039c832960d0916511495083b681cf13640188fd50076119422280e71fea04ac23a80e51f22069471e40e787c200c427580f11e4201241dc40e580e200c47ea803b01da06dc7228289224d038678980d707c23fb41c18459101610742fc85e12662407c1db87731cd5035e1f0880b007657fc83383f120ca44ec2af87fd29fd02ae0188fd5032603bc3d487ab0852496c0be80311faa064c01d81b520d2417c22d8fb3214e035a044c29b20bd01b63fe818707be1c443174059803200ec23d898b0d9a416c183906a80a705ac789403da6d649343a340378e260b0a018c58b006241840449067007600dc1f083eb03f500de0189061007a00dc01d805320d2175483280e702ba3c4c05580e080a71f4c80a808920ce3ec48b787af024200f40364031806213343b98053070201641df8487122901b67f38110806300c40368f12806300c483283f708a6014c01b803b1d2a3abc8e9848c806305e47c880310702022483380370b7a0fc47f387b310c602ac215906300fe11642f093b301ca240436380eb0d9a41aa075c5bd0076262c82d829d018e075416740e580761114223906920d616942d486b907bd02ae044906707e23f9c3d988630f56496c06580370b7a11dc223844320d6418c03f84f10156416a036c05300760fec0364059807a00ec02c80e08143472c789405981e63fd407a9015036601cc02c802107020224833803b1d2a02841f083fb07ee3c4c83280cb1fce1ea49158fb11dde41a426c81bf08be0dcc063906b051239da050c0f31fea03d480a81b301d6022483380e5026a45bc3d7815d1e260fd47f3408982c2065c01b808902c2059478980a1088a110c83495ff20c5065e265906082f300ec01e8e7482c314dc01b40a1807a00dc2de80e726d6493446e403d807a028207bc9851e25035e82b86d320b500f60ae803d20c2064401b81a3202a035c2c540f1a0ca3c4c1f884eb20cd035e0d980d70baa177483490671f621f6490695d70a7e151489d906281af3c4c2de9065036600c406583f3015e3f9c21587a90f66418c21488632bae14fc94289db088241ac366847a807b00f40658120807b00dc01e906702ca0644789824301131774832403d8b16035c26c84db20d2068c80a80f10366117c01b803d032203dc04487b5085205f429f839481ef) (ReplayFast.packedGroup 6 0x4c045ba4035ac9a06349a4925d2bee1a641c983b3075e17c45ee8035007a14841e84041aac62f845f18b9b08121a741e08656807b0204ab1823917c22f8c5cd8bab089615f4458885b087a10fc203840908e21f8c5e740358d32553c9a48716806300640188035007a0ecc1d58163134100f6018803502c6263201dc61b0e3a470201ac03107f6240c30d4031ac9a00c40228962806300c4019c3c52265009e1958026806305a402380278052008401395b4805f1c9c92a4013807600c47ea801320c601047898033005e0f8401a906107ee0e0483280d3003201843d591ef008610ac7c892151e5a06440d6804f1e2e4054077810b096e0efc01e954f20d21054026403d806a418401783f720ca010478980d3007a0122026c043006a418401783f720ca004c831842b1f223cb474a8381009e010478983e100623f5401980d300c21eac8f781911e2e4054077810b096e0efc26a87b310c60064221803d20ce00ec0df845f0bae031c02c81c9051213ec05a404380823c4c01783e100623f54019803520c20fdc83280d300c21ecc431801320c6110c01e906708ee11e42e09069037e010a01ac02f07c200c47ea80411e2600cc01a87ab00c900d60188fd5007a419c25d80411e26004c8318379005e00cc1f08035209200ec42391ef074610b47c893c3032206940298e56807b00bc1f080411e26004c831803b07fa0fe4832906101a64dac21280190f66218c1c8906b08c20382017c0411e26014483083ed009a41a401e805120c20104789802f01e245bc3d7936b19b64192017c03d00a24184020801320c600c47ea803b20ce3d2425d816f09ea015c2168f91005e109407e402f8586076c6ab907f005d015e01e803100a23f548309067097601040b7813d1272004c831804d20d211241bc8f1300660e8c422884d10821ecc2058a2f1fce14fc80a93111f21013601e8041006213cc272816e807b00f48328057009a41a40df85d52a91015e01e906500a241840208f1307d60272026c0311faa0104789803301b6004c8318449009a015c1eb802900a241841bc87a91082102c517853f202a06e40c481db1965013601e906500ae0f5c00f805120c2004c831803b1d2a10b40368f90807b004c831805120c20104789936b007a1ea43d585bd1082013497a859520d1015e028906100823c4c009906308a6117c832906907ce4dac01e8b7b0f52164c36e405180623f540208f1300660e0402e84d926520f5ca119065018a110422f906b20d2014483383f10b82022448086c70da20764340905a80a30e0402e84d907ae508ca58805102ae117c83480411e261364994906501a641ac22086210026418c03b8ff5036e015c02f905b051e1e6c82f82f31249015e0db80411e26034c83580570026418c03b80311faa415c4a783bd052649ac92592cb2a36223c73286ad0b3a11bc207405f8076417c06180c506da16d498d827309c101760208f1300763a54033906500ba3fd402f8f9100f60fd404eccdb20cd01ee0188fd501da0104789803b1fce1ea49158135036e01ea02fc04f00d9017689f838100823c4c02f905f08a60064009803b00ba3ecca9e894f0bf22e12033c0311faa010478980330026418c22180d307e601845bd87b310c602747fa81bb00ce13ac02c90690b82419a04ec0411e260fcc0188fd50066034c03087a9245604b4a9381b720d24d4c0b74041815e05ac833809d20ca004c83180311faa4184020837907c6109425d83a310922114425853f108221e44de864900d2145428885bd09b2032204ec16b0806027408840a190960bdc086409d80623f5483390610976004c831837900820ffc01d83e924623e4421683a3108a48acac8807b80f641a2044c01320c600c47ea803301a600f403090610f66218c23b842b1e5a3e4203dc5d529fd01b6229806d11d61234784809280db1944721405f87ea419c275932880a703bc80a404d9cca0d7497a4043803200ec36c86cd20b6457c83540398cd608ea009c01319b601fc01d84590072031c0de905e8073004c8328043009a5704405862100724184789936b0f6222943cf83e701a613e414485310a6e2ae4044905b0db20adc72886470c8a0d24004860b0e5901460188fd501da02c2026c16b0025010e01c90610026010c3d4936b00a5010e009922b09ca03c483440398026039c06b8f90802700c40098f910072010c026906107f602b2026c05f03220e2422c8051202a013483481b500623f5407790671cae1f34214842080bf004c7c88039008600ec0494039809a41a40098f91080e00e4036805e809b116c0188fd500a2405407780131f22419c01d807b20c2013404b80951076064400f8f131cae28cc20d87cd013a14fc3e2404d80623f5403d90610082004c7c8906700760954050801f00860134a248f13209219241f588170512091482b81f104822024935936b00c2017e02f9064814301ec830845b00623f54028901501de004c7c890670076024c0c88e570f9a10a40d680a11a6e14fc0be809d03661f3c7fa81531e250286349910308b601fc018803b0796205c0df85d7048a417c66b836f0ce20e142ff820d1b2a0d5203dc01301ce3e42028c0b300263e440d280131f22101c02890651c1601b678980d3007101460098f91080e00ec74a84510de641a42f0855900a2)) (q (ReplayFast.packedGroup 6 0x2edc0488be30a4e024401e8be28163010c5e69359153a0d2c1b2937f106902460488bb700864e8c5e6409192be02445b98011065617ec13f8bd5031a084c10d95b5075625ca048c4ad00862f34179809109f2237c28691ad094600ec08b89df17a9024653c8b5c8087257c0f381db00862dcc54e80d717c61c8c08b8bd5031a048c104821304362cac0488ba9016209bc5cc40d781ae2d72056c6af015903c6324806881df1a4c36440ed875e0842075c0bd0c95039e2c68ac4812f2afc04b40e186920382045c08b09bd008e01184a681cb140c09b40e18d0e3ad206ec21b1445036e2fc822281af035c5e181db153a05dc2ba832f046e52045db40d783b62a744d98ba90afe1c9c0f38b7300860d2c1038be3022e2f540c68217165602c442191348087446c0048be28077010c197804300da00ec5c38b8100222d843188b830e7a1a0c06b808105862d2c55c80af868638ea02cc527218500ee01d804316960164a3d8303015d01660088b61068601b45c08b770d12016410480d716f229042be84c30ece22d44e68b85106223cc34786fe815f1dfc741832f0dc9016606d8b8700da00ec021801116c22e0406b8b770d1202bc06e8b8501c256c434b8b190692480c02c40e180da2e045bb868901ba2e1402180db170e05ec8f6805881bb010c06d8b8700760cdc599873700222d8406b875f0d1e5364ad88b7f16fa037496940db80860cdc599801116c201b45c080d70d06036c58c8b77015e03843498611169503860368b810d062ccc39b801116c2035c5c2869f24c203761a18b4a81b700445b080d7229a2ddc057c03b008615f42bc8b7916fe14ac8d5406d80860cbc03680432b6e0ba2036c03b00da00445b0821716320d24021804d16f2035c5bb857d0d1a1d9c41f80db015e154a06dc77f09721d5a06bc03b00861c943938b8116f201361978260807700ec599804d066e010a01dc01116c22a2c06d8b7f00861cdc06b8b7901ba2dec39f851b094600ec15195af14ce164441c86fd03d1037654580db00222d841f28e2c81af00445b08a8b01b62dfc2bd8727216200ee0088b6105e62a2c1a5804d0086035c5c386bd0d0600ec5c040d796ee19fc34480d681b7010c29c8781009a0cbc61a40d7970a3aac5c040d5abde1dec11c869b01b901b61978042809b010c197804d16f201b433c80431bca0df406b818501a9035e02185df22f103565bd8a8116fd01360088b6100860cbc0268b0b16f62dfc09c8b4a80db0044021806d01aa2de41978b61170e2a2c1a58043009a2c2c5bd8b7f119e194c58794d70e6a0f942bd87ff1d923a7206ac01116c22a2c2bf8727216101b60218207008622fc599877f00220a8c03683e504e21d52036ca8b00222d84021806d16f60f9471688bf166501b6293804280b3040c5c1404380b22e240048b89008608240c6801680872e243c48b8916ee1c8c09185f30d222c64004897316660e4c0658a8b01d200445b08b8902462c641a486910be606345a5804309f21a8c03640d186e2448a01dc73d00764be43b7931c807703540688695279200ea068cb330e6e2e1c0688011042e2d84057952f1631034639e85f10d361a7c3178b85239a29dc068407b8d2a502c03d83ad007503565bd8b330e7a004410b931f065e2d840578b1912620d2496c878107c900d601a934881a705dcb218ff8815b17e43bf868f154a02b437640d18bf21cf4ac588510c5d033e02080cb898a071c29440c986861d9c41884fd1ed23fe42cf870903ea16cc67e40b58d0e2382059c68f0be60c3c21c83048163095442182ad04aa42845cc857d0e461fe2057cb8723ea2d82056d53b279d014e1a680528157553c4e4934900950276393913481130cbca69405b8912016a040c32f00d501ee0b392f880db39ac258406794522bf2032c5e9139901862f9958080bf0ebc4b9405d8826066a02cc0691711015e34a878500ae17742ec92c900b21dd4a6a81ec80b31e1434a80570bba1bd42ec836d03da05ca02bc6950f0a015c2ea85cf0dea1bac3bb86de80af1a5402c86950f0a174c02b8f951eed01663c2808b0dd5015e34a87850bb609ea029c5810d1a2172028c81d209500d634781312b1500ce0198034809b146c3a6402f8e6a165c01740498cb24a1a023d54301aa0d9a021ced529f6234c34d882904d501061c98972807b1d04a26403baa0a39b2018c3cd006a00c41be8019028d00d6292964d031a00d49a48dc9288a1a541d9803b165a479c4b18ec5227e2e6c5f0867f12c60f249678771007a1bbc15781450b5e456c2c8812e807b1b8c0d8828080770634b268b9b006a07345d5857d0e4e479c9a48be1288a2f742f2803b12c60d341338a9e80771a945cd867f1d8608f45af4035831a4d24b269563006a2f845f18b9b165a0f345ee803d0c3e1dcc4e98bab0076102450d88af16be0d143b4403b831a59345cd803d0c3e1dcc4e98bab0afa1c9c3b7861b0bea4d245f08be3079a2f7434e8035165a135c5e784710f4600ec5ba403dac9a06349a48be117c60f345ee869d0bda00d45968b9b00320e4c1d983af07562eac393803d00822a7c5f18529080e1f8c0ba8bce808312ac0c6934917c2181c2c38ec5052a40dc0b88b4704622d7a01ecb9b0afa0e4c5f08be30bda2cb40208409159e286c45988b1107e216c45d8bcf03c2) (q (ReplayFast.packedGroup 6 0x69473f877f1d062ae4047815310ca026c50689e1138228941a18727119619fc3448a531efa293a04dc77f00e601dc76e8595110a23e404d89d9235e126490b8992813701cc03b8edd110a23e444388310b2a01d47fc91af136e26ec4c88e110e8246d44da408f80e601dc03a89e514962d545d0935b1ff1023612a809b01460294053807300ee01d4046808f018627945088a4b16aa1a142b98ff9019220bc37d8eac818701cc03b807100ea054c42a8156811f0564532408d834a161c0ae8163018628740468b8708da0522046c1a502ba161c0b180c313e20234047806f00e601d44e78ff9106223ec9438a47203e16b43e38591018e46bc4d6832902860e1a0a4c58702c601cc03a9021207a09d413982a1029251040ca40c38b0e01cc03b807502c2059481f9021207a09d413982a11da6510445080c3032a52f20b2c07300ea11cc23889f7136e3fe441888fb250e4dc450483cd12ad058e7f78ae12a990586039807513aa26c4752885524ce4d64745899282bb06940478a1114ca1a142c3815d13ca39fc037807300ee01d45aa83431ff220b441888af11f6196c9b88a6112ae10642fc81610ade43542c89529235e268a0b0c69300e601d41238ff31ce64074a20876726622ae20aec9e500e601dc73e85690ace12942c88ab909fa2d520abcecd13aa26dc0ab8a0c82b301cc03b807513e2273c52b81579c1a3fe20a9c07300ea499c0a989e11ff227020a9c87d00e601dc76e41498af201cc03b807100ea05244f88a7b139e19fc7fc843b10b620ba0a4c07300ee01c403a8ecd10aa499c01f814793963fe44f64145906205067fc89b682734e3421191c4826f026c005807100ea3bc47d087cf1f3904c64b2873729e104be0709489260104b69ae8e7e81f30d1c19e40bf91ea258203cd2710cb500fe03b807100ea3b34776865a802f4ae403c4005800a1814657400584fe005c05f80f9000a04b462f88d1223a4a1c07c812d017e09fc67f803f174103e603480f9022d04b613f801716ce02fe08b80bf00d203e609680f9022d04b695283b0817f005c05f847f171a4bf4469886715721c8c5a68343116a182c96f8b8a817f18f43198ab90e461a2405f803f174229c446988b506862d3a05fcb9d0d122ae4034874b0e460e7c5a883430ece48b441883690a12376c8888ac71bcd00fe39782f509fe3b6a00bc633079a02fc00b803f073e2e9201fcab929062d044ab872b174a1a2428491871daa304446988d1113a219c40f8233097a00fc384849d0936460c17f885303de109a05fc2e3022d005e13f8017079a18cc6804017822e0b8c05f8017079a2c6c09686331b1904b6096863318f904b62848ed511a2447408b8069182246bcab0869b0b2240d409683431982161c3e38203043e331c0478637042a03bc4398cc8825b14249ba40bf879a18cc6d24017817a02fc12a86050e960024320801701f304a42988764817f0954004811700d202fc31e803d0d5e57b407c829f1ed651aa08fc2d92b420c7cadf91be820b18f401e40bf84fe02fc55c868b0c0a047a05fc349081901fe03f80bd8012045a03fcb250d1a4ff415387230ece22d441f88d3152e01fc05e8bc70f1e2e8a05ec099024a16147e7928f09f24bf45d8407f80fe347c6928801195101fea818b5680fb073c0ee407980fa01fc05e80bf24c5013e092851d233a4a8458780211e92128c0278079025a38c4b178381077604141579122825b030c0a0894309ed01e60df92a11f9e51ba027c12500f2008456a95c91c62013c1c0802c82570084008411380424b9457741058a3a128c00f8833073a1dcc9b640bb8d2e0b040ad4021894656cc2518e5b233a49a41d4811306623a642c48585025602ec0108b0f22d902ee09e842f0059008628c83cd00423a642c281130d260ea48ad81110bc20f2412286c30cdd008674c85850b12044c34983a90946396c93483cd020a01f401080bb017e28fc1c285b70e1e10bc4a341058752128c72d81131d321614095802d027a0f3426685890ee20cc4349919d0a322c3c8a59285020a19bc4029141128e09340a49558820b456c2aa810482571a4c30082470221044e74c81130752128c72d8773099a21d4a754113825604b400c83a9075e128c72d811322ce0f3430189ea8227467428c82b5025e04f4089955903724802097c0190752128c72d9144825b49a419883548257146493484a30ed61c3438a871913fe07b48e8919d025639d43bb828682571ddc3164121a2160df2088c6710b5619d2086cb75153e299c5e7410b895e0b84267837d0c4d042627d90d681fb21ec3ea40b5868a02d207bcb1b055a2d8a07ac50111e102c69528352806b1dfc01a40918e4a1b2a03dc0351e021e1c1aa806280d7083c14340498056134a021d40b07f201ea01ec043179a00f454e80d7170e0124083812517522e64283857b29ee0e648d0404981222f8c1978043179a02c45b9803d153a0d2c2bd80d7170e0bc48d2871300d62ea43938507009100f60488be3007a04a419782eb0e3e51e2024c0d7170e010c3f48b99179a53e48828b2b042e220201ec0b1007a02445f1832f01ae2e1c0218bcd1752141c1aa80492186149c5db40d7807a2d140488be300862f34197964d176e2a045d486c504ba079454e40b1812223d45f1403d81222f8c1938b730162) (ReplayFast.packedGroup 6 0x1e60398075006a00e475187ed24ce3fe43f8885900ee01c476689b68073000c47e403580161a4c4b08003025a25343c09646801702fc0398075001600d401c89cb13da29ec7fc882f0fe63a8c3d38a608073002c01a80bf00e601d403c809b011a00e407c89b0807315ec03980751ff200e433f89b6813701cc03a89cf1ff227c2046c07300ea02347fc87a713c902363d38b5480f3002c01a807700ea20b441788af0fe63a9c32f8957017e54944f48a6f1d461e9c52e4035800601dc03a892300a220b44578ea70cbe247c007d52512ad002e001807700ea002c007892300f20142007c07300ee01d42bd800f1d461fc43f688af24ce196c7fc89ca801f02fc03b89b113da0d1c37b400b80ee01d4005865b116622c445787f51062216c0078051000200d2028c003017e01cc03a89051ff22422007c00f007f02fc4ea400f80ee01d432d88b3106201cc0a0400b817e2584001807300ea248c4e589ed14c23fe4416883110b223ec9b88957294a280450c807700e21604a6440018cf6003c005800100e601dc03880750696160417d87691d964d9c0cf846f01420e9a01cc07700ea0d2c75187f10fea22bc01c4035817e000c48485810cfe2584096807700e201d432d869f007e22c44f2885b0f02160c0aa8ecb087a4b944ee846508de27ec4f487350bc617a4330400d80e601d47fc400392c202fc0ed800d06460034001807300ee01c47d7803520650036001835500e601dc038903b034a3ed2001c00300e600342c8808d00a225b44d88993068a48a495791ae80a302341aa8051001a45ec2c8800300e601dc0388075013624cc7fc94f1105a20bc38087371f0e1f7c442855104ee03844cf95b11359026e0398075026225a2046c051001a45ec3a08e7f00de01cc0389457022a0c8c16c83371f0a48dc899904080a300348bd807300ea01441aa901c80a301cc03a83292035012675289708073197437c8766806b06a4a2b400d801a00e40d4803528ae0cbc1aa8075210100e601a807100ea3e6c04d8354806b003400191c7006a04e42b0809f23ed00d600681a5006a0034038939d1f7500d6336800300722144006808d00a2012401a8003014606040ac8095014b1a844ab40358cda00e44288035012b1cf4317403592ae4c84051837f09821cfc35080348093199400180390efe1bb422880492a6501463368003012a1dfc7b3824b005601442694095812a0234006800301464e7405280a70d9a028c2938034814f01c405285c11f7102960388fb6812b0694006408d801a069400680950006023401c8071014a3f1c2e085271f91029600680030cca029204ac0030cca02340d28095014b471c0d392131fd60dfa04ac039238e01c47e385c11f92069c0dc87751fd64c843a8803523f254cc7d440358b2e291a006c003012a00e40018095001a093c12880c526ad003604a800300e601c403a86650cda00347c68e85208e00d40529043015a0b3481686d102b227c44e78587203e53c439a8a46814b19b47f78e430efe1de4920400d812a19940018851014a003414b93ce801b192400680fb1fdd003600680a9014e01cc0388f7f1f1e3e0c3ce862312b9029604a866d0cca000c0398071014a3e2c7409045006a02b406182cd0d9e40aa056c77f0de23d9c96140358006028c3bf80350159029604a866d0cca000c06380a5014600d452e87250159029605280c30de23d9c8c840c382b2165c2c380c2818f1dc43bf80a3014a05642cb80c3a03e291a052c47112e227540388075025d028e039807100ea036204ac00300e601c403a8fc1204a028c04a80c92042030c06380a52046170406cc9e516aa25fc5328ff91d660382063c0c70129030e04a80030efe030a064cfef08a21a3c2ff86710b0e1932063c07500e6409c7e0800301863fbc164902120321b4401e40c38d1e56c49e385fe815b01cc038807513ca15745aa897f14ba3fe4345882d10621f7c3b380e10ada26ac532409580ea01cc813809514c21a7c80e8a65117e0d5204ac07300ea3f0400181df204201bc2e09023035a03640d580950dae007c0b68126814b01cc03a87532035028e22e8fc100de01cc03a80d904424072046c07300e201d44f28b5512fe50ec7fc8733105a255c3ef80ad01c22992001c0a3011a000c2f5807100ee01d47cf8fb51cb23b7a051c08d000601c403b80c50bd64e6c7da409f8e7e1cf4ae040038006178204dc07100ea0ca47cc4003811a01cc038807500063e04aa88f868007023403b807100ea06040018f9f1da63ed2001d17b2766027c255873f0306060405187610b0e589c046819100de01c4a8384190136145c06180ef048a29dc83a8f0d1222000c2938136813f0294558809b817202dc0c1808d00de031ca6784190d261d842c39627013e046c10f806b048e40d48a1809b0509031e046858700de01dc03880750ac23e7c12390d50236027a052c1810d2601bc052871b0ac23d42052c06f011a1d842c39627014a007c34981810236030c06391e90cde091420b809e818f1a4c2fc86730b0e0914336809f08be158a061c69300ee01c403a815f01863e7c334830881871a4c20b8fd922860a0a052c6930306060406d80a5005a01ac12390352a76057c07f40a58d26060c06d818100560b4c2a340a3894a51e204dc73d1e19023604686972b62)))) (q (q (ReplayFast.packedGroup 6 0xc844614061801e0e341c5801f0052009401582d900220c8409090f7144e0cec1ee400f86424cec00880611c6609f4037837d001e3964038933b04fa38cc037837d001e0044b1e845305b208b4296862680e34cec13e8e3300de0df400780112c7a042c16c93e309de01c478682e880e300440d7406f81c6000a030c8c301be000a007c2d91eae003c18a404b859249bc771805300960bf494f404b842e1a64a6982f12a9e012a029c0530f2a083cada4053842a4762028c35b0bdd01261ee95e522ee1a9c06280b927f1009e04081252011006e00d8026807f18d45df40399c0652946fe4037a8be2c8201ac2252229003e2778626801b1f2469687eb2506263c494962114b628841e78a72801704ac0274003831e4492000c9330002000c41b9502800724cc414800d000324dc000844f12a6003c01e80570016000c00080771292253476a8e9b00d214344a080610075003e49b80010006003c004874f0c6e255c000806904fe01bc0088953010e017c4a284ff1281003e3958000801724dc008800b001e0004391806f00ea254c49e8123031a03744968209044e131447e400f800201a40058937002200040378953031a17cc348821304360cac10095b4801700d449b4003926e234c001800b001e00d62278000801f20a400089c5001e00244d3400b8002234c46a80090002048c43f882910220004391807300ee002c4e789690f0e1a5402b8b551dba270421c890500a626da005c001031a0824005800f12c9002e039807100ea0d1419f826d05aa1a344cb4003926e000c469800104fe20a400589a7138a003e03980751d15002e000812311a647ac03b80750cb6256c039818b000209fc0078983001625ec4b8807700e6234c43f8e6112ea215c752904f12fd002e46988570015003e000827f11a6215c408807700e201d4343800f041209b44a9834d11fa19f44a68ecd1279003e1298000801707cc024897e80070024000c00b017e003c4c9800112da01cc00187ed24ce52344d84003807202fc000800b12da0d340398071006a27940018107024a067c2bf89d88007000c4b04035817e002c01c800112da0d3403980710af60672007c039017e0004005896d069a25840398071223627942bd819d001602fc4b081cb13b21c9c3f98039223627942bd8329000225b44d880b5205227c2005c03906962584039807100163a8c0ce8199129a15d42bf810712923ff44a0400b8fe620f4ad7803880070cbc01b91a4800300d4000800b00a2000c5d08a4b0aea02fc4f2896100e601dc03a853316aa3fe40699481105612543808709147a208ca78873f24d2164427b927d1345000e05f84b7011d0006028800b017e01cc03b800f00ae00044f089f10aea000c730888511f254949b889568007015c05f89f1001627844b0878100e62764001852b1a6a0d84052400192c20004007805100e601dc0388075069600fc2ba807901363fe4069882f092a1fcc0cf81071c8e250204dc9610f020f2c2c489ba80f300fc2ba834b00ae02fc039807700ea1c9c7308499110e21f40698831136e385404d403f80162522007c00100a2002c0078a4f017e002c4f0834b12c21e041e58589141a0284512400f800225843c0805100ee01d42ba800f007e01e404f83cb0b1228ac24c80d31389027e1a5857500e601c404687f5033901e605f807300ee01c44f480030d1239841cf809f110500fe2ba89610f0202fc039807700e23ef444188590796162401f89e91f86276201fc07300ee3ef444288f90b3a127c2ba807501a646bc88d8990801f00fc0398075001e0514443400f80e601dc73089610f020f2c2c48a04800325843c08051001601cc03b8075001e22c444280a70002028c2ba8e611f7a000c1a5906d26ce19fc50a400392c21e04001812d017e276403c89dc8147002c05f807700ea2784527834b26ce16045064001801601444b08781001e22c444280a710b622cc3fa88af017e015c05189e114ae000450640a380ae002c02889610f02003c4588885014e22cc41888a9000604b405f806f00e601dc2ba8e611f7a153c37d80a30b1214ac076811306c22dec04d863912ad028e4ec8a35069619ec465400f92c21e04005807300ee01d400780a70cb6197c051895700ae0d8452b852b1cc228d2053c07300ee294c2ba8e611f7a1534518814b1485028e039807700ea3a9c32f8a4f12ae398439e918b1455003e4b0807700ea221400780a30cb6197c26e810312ad028e00580bf13da294c535834b0aea1c9447086891431003e4438831017e01cc03a814700ee01d432f800e80a3000c01a891b00a225843c0800b0006245c096807300ee39847de890f122601e62c48112806b002c001807300ee00d448b8edd00a3221c4188050806b02fc01a8347069626c201ac57b0016258405f807300ee01c401a89e11dba221c3fa819f020e515c4c98291136100d605f800b1d46054c3f6400b80f202fc00589f1006a000c48489d51d4a1a1442a885924ce26c42bd807300ea0d1c19f86fd1191002e05f800300f22424005869312c21dfc97889d913aa26c41a380a129c627a2050c07700e21a241cf8769013f216417d4079806a01cc03a8039069615ec75187ed0fea499c7fc89b7011a271401a800b00e601d401c8ea30fda499c7fc807929c6273a046c7250e05) (ReplayFast.packedGroup 6 0xd8a02ec72316c603dc89a404d831a002402280690426086c09180050c92284c016872316d62c8c02e914d009a00f2022c02d003601bc0c68213008a282c4b9406f800a079c5e3406b8436063202ec56d098e2ae202dc563003d001608280bd26b201a4066800480ab0eac2f996210d22084c899822700ba0442026c0552691012e5e393a3176100ae391914d00920f3401581232af62c72024c123164d00ae391914d02462c7a011c02b0045010e09491b72356526c3b287050d6a281a016c003005900e616c897d2b420c7c11f93e2806f04f427a91b2805b01a4016803b0c86012401e40358e3e00d2016c0690e960342012c78705821a5c24b8439003f009400f8b68804b004401c964d0072009400f853520a62da2012c01f007216c40128d151a3a165c013832f0a7604245b24025a8a600e200fc05b177a009401c8043006e54943a58b210692007a012c02d007201340258737006e0094a9280432c9a2c848438b9f171e210c1a4870a809701ac59d403786be01ac01c802d06aa0cbc044805b177a010c0258217006e426a02dc02d26b22cec1af82f300720d54037805b006e138a02dcb8f00de00e401680770af215f40408b9f0c0a04a4058807b0e0a00ec197852b00b5020601c802d0b4e37fc0fb807b825214bc07384a9293501de03780390e6e00b401e894b00ee2eb4318863f177e00ec39e94a31776421c23882bf09f604fc5cf4077807201bc01e863f2c9a00ea037c02d007201bc389905880df4c7c01c40618c7200ea01cc039178a00b4034807700de09540308bbc80df01ec03b806f177901ee03b8bc500d200e40168061186d01de01c8bc500d601a4347875f005a3c240024039978a01dc5b4803d00f61c8c0918b21229a00e455d8b9e80f700f45e2863d177901de03b8bc500d609fa03cc787016501de03b8bbd178a01bc2f9869112e6063400883ab02220174124917280ef01a45e2406f82462f12036c29920ba4a1a030c5f300c101ae9ac802c807f11bc01d40398c86017c01d402d807e01aca29806d007e01ac5498077005a00e439294a500de2da45908bbb0d16299a01cc039192500b60368bbd0e4a01ec549806f00d600fc0168b690ae22efc59080790d161dfc9018a67226a2f045dd82ab0902227a03dc02700d501de03589a9007d01be036806f177900e6310841f0072347c73783cd1bbd01be0378077007a18c45df40798e4a035c1658bbe80ef01ac01f807900ee0cbc8a84079865a16ea03bc06b00ee009c2c740778d2e22fc3b18fea80df01ac01f94a505722e3c035802d011a20fc03795af152501be20f8b6880d701ac5e2403f80d62f14197803b00de18fc01e84b5007d01be0368bbc806f00dc5e1406d80da1a6410b80aa80db01ac5e2806f00da514c01e8b69006e01bc2858077005a01ec60d868700f101ee01b806f005a1a1403cc50b013a2e7a03bd33f1b0e1604576406f80da01bc01e407586aa3ac2037c011006e01b4001803b10862e3c59d846f0e6e1b6c34d869f058e2f0200fc01100062f1401e8b3b16d200dc259873725ae4fa45df869b003e2f02036c06b00862f12035c5cd005a002408b806d177a2a4c01e806f00d501b604c820900da1c8c0048069022e1a3c5de8a9316422e3c2f980ce80e70e4c065406d8012048c08b8bbc80d7048c590818d04121c8c1378b8e805b2a4c1a38b52802f568400b821700d5005e18f95a512fa19e400b802d0bf211a40798338805b006c33c80170ebe01b41a78351000600b43c38ed1058223948258aa9264d00b6ad0802d042e0c9caef402d8cf2005cad0820f12fa00b410b8327071e0024162406d802e0c7cad2897d0f2601b4039822915a101ce483846880db56943a2814d159901ae10c80bb2681000617980731c5a0bcc034800100e656bc398883528c220e446a9117106e0bcc03981170e961c8c03580750d1e01b41ac8f3d1b5a384c4cc8d071cde31140108dee80db0bcc036836a80eb1d2caef9123079a01d2035c83f06961c8c0358b9280eb2edc84982bb0b3a26cc703406d9072235488b83cd05e6045c3a5868f2bda3cf44d7806d05be07e404c4073822e2a5a000c6210e96577c179800100d21a3c31082f3022e1d2c1ac8a971e7a1a6c1a5863b00761884398874b25ae0aacaef868f082100063988117152e0d2c03994012b5e20dc41c88350fde208c88e877b0c461aac3548ab505f255fc16b84db036e2f1c2848595000204d43ec920d02fe3a84a0f8083100d01ce1a59374801b00340014071869200445ba406f8d9e1b545ec406d83ae2a6a024c12300060dac024406b8d0a25aa030c30f0609012600180691d0e0e4c0c6820900921a6c03d40498e4617cc02b804301d21a54036804916262a140658b34809333c4608404391ea22fc3bf87d700861d74024405586aa018ca7440438086203200ec31d11ee0074049806a804b1e041978930803f17ccac5829f012900060008e44801f000492c400380760b64008800307024cec007832121ca0c6415294d4801f003c001910d07024cec16c8321028604ec1be89c700aa0bb2007c003001e0e0499d82d900220c840a192e329620cec35d400f8702003c1c0933b00220cec872400f87b20f5c11588fe8007003c1c6801f05b20094015806103da43dc014838b144e0f7405c80032bca)) (q (ReplayFast.packedGroup 6 0x9402f8a0f011a0102002c03d00e2028c0308011003a00240038005008a084c10d95b4808b00f403880a300662ae4030801d0042170c016805f008214141a28048801300cc507805f00662ae4030801d0042011402a80790012170c28283450099011603095a5020e08240198ab9003a008404680450012000403b8345038a0e7c035400980c2004400e80332b4a041c004802100fe020c134808d010100ce03080110036021401980312c2902160308011003a047c0038085078a07fa042c061003a047c00381d9002a00040088525003608245fb80850e3e1c64389871d05ca132483a8939080a0184008847d11ca302404f8a17004a130c023408580c200740ec80150b860bac0838063005a021402340a383ce0182038c32b00c10196023857d004901860128727004200ac023857d015e0122010c021008e1a34016403780021a240234021808e1a2433f80cf000100669a38eb680171474005401780ca285a005c021004e00640008047015649a401491230e6e034450b800b005a01c439291ad00c6589453188f30efa119400b80a28017009c0058019816a00640928ad50c2a0eb41da862b0eda00dc01080270946018405287432a4102d6092862b0ee614740108619097e32d201bc12515aa14741da812525423c8405a80d50e860f5401b81bf017d00de01081250d2a555c790877101a61db4251926909ee10bc01b40d5824a3c843b880210d2a555c35840d38d2a51143584021862e0f340138519235a008406983310135034e0698209003222b435a83da81a714648d68027000202942f380210116128c06983932b65034e04389cc819f3df450b40cd801e02d4268406180c200f203dc3e100f500ee1f3803a81970fcc01d40c987d600ea063c3f10075030e280803a817f14fc2db401f8aca007a05ec567003d02ee2b5801e8173161c00f40b58b0a007a059c761003d010e3518042815b4a9409f409f816e03aa042c581010902362bb88e2805f15dc0174087813e02344d9808681570e6c01d407d88da00ea00ec011003a285c03e80ab048a074405640b18052248402040ada5720f0a055c2c100fa1a5c0ec831c80fb007450b8a5f25720b043c38697090a1bc405c8aa8803b55f43c386970582192400e86f505821e1c34b847d00fa06c40ad407daa461dd40e781ad24a24ac200ec6490f0e1a5c173957d0d6e4ae44d2847d058201f400e40a981ea00ea000c00117ad01c60008070801b000400640a780020432033c00100cd02960008bdc8147000418d40a180022b3a04fc00115550276000873a813700041a04099800225ba04ac0010589024e0008608802b000400a408f80024282046c00102a1022e0008ed881130004a0b408780025012041c00114d102060008a4880ff000451c407b8002144203cc0011b8d01de0008cd480e70004695406f800234f2035c0011b3101a60008d0480c7000454f405f80022f3a02ec00112c501560008c2e809f0004665404d80023342025c001159501260008b5e808f00045cd4045800230ca020c001177100b60008b2c805700045ba402980022d1a012c0011755005e2c8808a801f129400f40098426374c002c02901ba2fda000c0010012017c0164001801200042de80050e962e4c007833100fe013c025400f805a00144aa85310085002600085bd000a2ae40048017152e2d5c5d180010a121cac3a788db107e236444c88d1223a00144a88b9300561b1c02093430d1a0bbc0128b6d23764acc02385990b361dec147800e80830004395874f11a244740028343068a2db40128b24805700145c980010e561d3c46c8899005a035c4c486370b2e2f441e68bb0802f00042de8ab9024601145a78b150a1200ac00b8040805701140008b4f02462c54004802b06922d242498b51005a012406b8637079a2d62024cb4d126a048c0c6802d0002037403c8227009a2d6a022c0090056048c0c6802d000201141a18345125e2c7458b8493163e2c6c024803d01ba01e41138b29009b369c00f4049805a18dc1e68048808b0634091802d000216f455c804d008a21bc16d80dd0a12089c6fb801e808b1cac0c6821302461c8c45a806911e60112026c123000216f455c8843268601a44079621010e280a015c123000216f455c8a8f02662a0c28480410d1a2a32004c00503220024099834702462d5a004c0010b7a2ae4002800916ae2d3c091850926862c5400bc68d169900260c880010b7a2ae40028009007a00ac284804d0e563b549a188d311a2236c414911d107e540c5b682ef002e035459f404d8002002401e802b0a123b5446d883f2a0600042848ed511a2447439585bd15720104016818d024601ac109886f0a86011400d8548808b53a4031888d06021dea015c0050e462e8c34a818d0246082458e80f117162e9c2f980731d0d0026000802b001200b407283cd1739002636380010b7a2ae4284820b0002142436385bd15720024020c041245900ae00085bd1572001431b8bd1174a012439585090625002634280051726048c4214001800a0024022802b16da2f1c59f81db000100ae022804d005a015c06b811900d21a440918055162e18dc0248e6d03b616e41c9802a80ab00b402b80d7023225cc343818d041201a42f98691024600b4391839300aa0b4452a88b5106e01740658a8921fa) (q (ReplayFast.packedGroup 5 0x26a40014007a1220002002c59d0b2a2eba000c00500020e840168011000a0494000800900ae002c003808902da0332003c001000a002c00694a90efa23ec47c883f113200040048057001e001c04d8087000a0c5c005836500e623342e34011808e003c0028001001a001c1aa8ebf0012015c34680a6801300b4023800f0142026400382c9011e003c04d8087000a000418b8015007e002400891350095005604c80070592023c007809b010e0014000800d00de44d47588e4f0942025a004c009000e0b24047800f000a000418b803f0022068413740118032393a004c01101320e4c003808f001200f2008c001000a001c164808f001a01d2004c00f000e026c0438009226a01a2004c00f010e001c04d800500020c5c01f80a114b10006000800f0036000601b801d00021c940038009010e027471d4009800a02b4002800b0012021c011801100d61cd406185c48023008c0048087004a001c00e80010e4a001400586890156004404e87671196008400b89cd1062447403b86930dfd0026004805f001e011c000868900290096023800900be0094000860d001e00562bc80010012007439280af00290096000860d0e4a001c002800b010e008c04e80210081008e004805e8023000405580070136022c392807d002100260048785000a1624003800306064bec00780870126022c00e80010e4a38ea004c1db0011008603e80a8802b001409492a5004600d4a4d84f9001601dc5aa8015009e01f4241400f800a1b94952816d00850026003809d012a021c00480010e4a001400593ab00810026002800f000e027404a80010e4a021c934956f00110076003802a8037022c003809b000a002c020808700021c9400380052756003c0929569014d00565aa8579009d00460438005001602a40338a588013001400580b100bd001e1988005800e0184008831f000a002400e8015004200940188041005e079c02f400580c2001cad281072b420b644be831f0012007400a800500ca008400095bf043a18c40fe85fb014a079c01c8745029e0c541be8311092a00945078e4a800f00a400280490012007400a8065000e00042739267012223cc02280a50e6e4e4caf790130d3608e450b85f90cee101c2e18001003a0024016802500c6078c0234007808a029403080090022001c374832b00360ba41e39132808b00143508733009201940048021005a00941a2872724c100ce06091a6803b0764030400980c20044004828d000100260028631014a002402e806106560f4c0294009808e00940308041001200040f3806d00bd00261178060800b00f40108071014600cc00282f1020e) (ReplayFast.packedGroup 4 0x20cbc000800300160004004964d0002001c0068005179200245d980270a76427c5d2400d800236e4004c00905ba000425a800709120af4006400980020b7415e8f33001e002485e80c900b1002600082dd057a3ccc007913f2182031c02c40058c42002415e82dd1e660014007d4b12bca004485e400580120b740028621046a004c00b80010c42118453a86c28013000429180010c4200140048ce9001e1184361400f8002002482980050c4208d400980070032000431080092b82414c002800f03821afc81790bf218a151405d80bd0e220dd2007c00f0012001431082350026188c80390db09b64362007c0010c42005429d8001000a001c8298ce90d862ebc22b835b08c6003a00cc051002f188c8634015801200048298005002a37448634015800a188411a86230025003e8628f5f2185002629d8000800b000400282dd28a60d52002c009000e452c0008007000a43140c28032800b000482c871d0e261c7c00280b929a602cc06280b7000e164402d801f020242f40078db9096a0af42488f33002300ec860400fab82000408e8fdd0322136429390c30976043c7f680fd00f5001600080c50182001c05f800b218a0614002400d9e66032c860400b86aa002647a80008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35714 : (runProg 6 (evenMask 217) (s35714,get4 s35714 0) p35714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h76 h80 h84 h90 h93 h94 h99 h102 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35714 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7242,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4499,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1853 99),(R Z5236 u102 102),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2551 121),Z5821,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z3737,(R (R Z7643 u28 28) u31 31),Z247⟩,⟨(R Z1124 u94 94),Z4724,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2073,Z5464,Z2073,Z2073⟩,⟨(R u62 Z2781 62),Z6273,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4056,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5030,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2247,(R Z5603 u102 102),Z2247,Z2247⟩,⟨(R u57 Z2940 57),Z6742,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z629,Z4228,Z629,Z629⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5132 u20 20) u84 84),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 Z2368 62),Z5703,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3302 126),Z6920,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z7338,(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z4548 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1922 u102 102),(R Z5263 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2613,Z5855,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),Z3780,(R Z7692 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z4923 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),(R Z5509 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 Z2830 63),(R Z6456 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4100,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5065 u20 20) u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2274,Z5627,Z2274,Z2274⟩,⟨(R (R u121 Z2964 121) u122 122),Z6823,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z678 u16 16),Z4340,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1732,(R (R Z5150 u20 20) u84 84),Z1732,Z1732⟩,⟨(R u63 Z2417 63),(R Z5730 u102 102),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3333,Z6978,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7385,(R u1 Z44 1)⟩,⟨Z1046,Z4600,Z1046,Z1046⟩,⟨Z1977,Z5295,Z1977,Z1977⟩,⟨(R u52 Z2680 52),Z6012,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3830,(R (R Z7736 u28 28) u31 31),(R u71 Z330 71)⟩,⟨Z1223,Z4979,Z1223,Z1223⟩,⟨Z2161,(R (R Z5534 u93 93) u102 102),Z2161,Z2161⟩,⟨(R Z2875 u127 127),(R (R Z6536 u28 28) u31 31),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4151 u20 20) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5097 u20 20) u84 84),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2304,(R Z5655 u102 102),Z2304,Z2304⟩,⟨(R u121 Z3048 121),(R Z6850 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4391 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1764 u102 102),(R (R Z5168 u20 20) u84 84),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2459,Z5755,Z2459,Z2459⟩,⟨Z3382,Z7022,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3691,(R Z7589 u28 28),(R Z163 u12 12)⟩,⟨Z1086,Z4659,Z1086,Z1086⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5436,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2746,Z6184,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z366 71),Z3873,(R Z7782 u31 31),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5004 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R Z5573 u93 93),Z2212,Z2212⟩,⟨Z2912,Z6664,Z2912,Z2912⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4183 u20 20) u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R Z5115 u20 20) u84 84),(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨Z2339,Z5677,Z2339,Z2339⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6885,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z800 80),Z4439,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1818,(R (R Z5188 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u80 Z2500 80),Z5792,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3430,(R Z7132 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3521,(R Z7259 u31 31),(R u1 Z10 1)⟩,⟨Z864,(R Z4519 u102 102),Z864,Z864⟩,⟨Z1879,Z5243,Z1879,Z1879⟩,⟨(R u52 Z2563 52),Z5826,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z269,Z3750,(R Z7655 u31 31),Z269⟩,⟨Z1129,(R (R Z4908 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z2077 u102 102),Z5471,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u62 Z2789 62),Z6292,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4071,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1377,Z5039,Z1377,Z1377⟩,⟨Z2254,Z5609,Z2254,Z2254⟩,⟨(R u57 Z2947 57),Z6758,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z647,Z4239,Z647,Z647⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5136 u20 20) u84 84),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u126 Z2386 126),(R Z5710 u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3306 126),Z6926,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7347,(R u65 Z32 65)⟩,⟨Z954,Z4564,Z954,Z954⟩,⟨Z1927,Z5270,Z1927,Z1927⟩,⟨(R u99 Z2656 99),Z5863,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z310 7),Z3801,(R Z7704 u31 31),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),Z4927,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5515 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2842 63),Z6480,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u90 Z485 90),Z4116,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u76 Z1430 76),(R (R Z5069 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2279,Z5634,Z2279,Z2279⟩,⟨Z3018,(R Z6830 u31 31),Z3018,Z3018⟩⟩,⟨⟨Z683,Z4348,Z683,Z683⟩,⟨Z1740,(R (R Z5154 u20 20) u84 84),Z1740,Z1740⟩,⟨Z2431,(R Z5735 u102 102),Z2431,Z2431⟩,⟨Z3351,Z6991,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R Z7491 u28 28),(R u65 Z65 65)⟩,⟨Z1062,Z4616,Z1062,Z1062⟩,⟨(R u7 Z1992 7),Z5300,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,Z6032,Z2719,Z2719⟩⟩,⟨⟨Z334,Z3839,(R Z7743 u28 28),Z334⟩,⟨(R Z1230 u84 84),Z4985,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2173,(R (R Z5539 u93 93) u102 102),Z2173,Z2173⟩,⟨(R u52 Z2879 52),(R Z6557 u28 28),(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨Z538,(R (R Z4159 u20 20) u84 84),Z538,Z538⟩,⟨(R u62 Z1515 62),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2316 u61 61),(R Z5661 u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3069 u127 127),Z6857,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4404 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1796 99),(R (R Z5173 u20 20) u84 84),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2478 u16 16) u64 64),Z5761,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3388,Z7033,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3710,(R Z7594 u28 28),(R u76 Z182 76)⟩,⟨Z1098,Z4668,Z1098,Z1098⟩,⟨Z2036,Z5444,Z2036,Z2036⟩,⟨Z2758,(R Z6200 u31 31),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z370 71),Z3877,(R Z7787 u31 31),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5009 u102 102),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u99 Z2223 99),(R Z5581 u93 93),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2924,Z6688,Z2924,Z2924⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4199 u93 93),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1637,(R (R Z5119 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2346,Z5684,Z2346,Z2346⟩,⟨(R u126 Z3195 126),Z6890,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z804 80),Z4447,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u52 Z1832 52),Z5210,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z2512 57),Z5798,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3446,Z7158,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3528,Z7278,(R u1 Z15 1)⟩,⟨Z897,(R Z4527 u102 102),Z897,Z897⟩,⟨Z1897,Z5251,Z1897,Z1897⟩,⟨Z2579,Z5835,Z2579,Z2579⟩⟩,⟨⟨Z294,Z3757,Z7673,Z294⟩,⟨(R u7 Z1141 7),(R (R Z4912 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2081,Z5479,Z2081,Z2081⟩,⟨(R u126 Z2803 126),Z6408,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4084,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1386,Z5045,Z1386,Z1386⟩,⟨(R Z2266 u12 12),Z5613,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z2956 121),Z6800,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z652,(R Z4315 u93 93),Z652,Z652⟩,⟨(R u65 Z1704 65),(R (R (R Z5141 u20 20) u84 84) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2401,(R Z5714 u102 102),Z2401,Z2401⟩,⟨Z3319,(R Z6961 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7354 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z4575,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1937,Z5277,Z1937,Z1937⟩,⟨(R u52 Z2667 52),(R Z5918 u31 31),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3808,Z7719,(R u7 Z317 7)⟩,⟨(R Z1204 u20 20),Z4954,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5522 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2854,(R Z6497 u31 31),Z2854,Z2854⟩⟩,⟨⟨Z512,(R (R Z4132 u20 20) u84 84),Z512,Z512⟩,⟨(R u76 Z1439 76),(R (R Z5089 u20 20) u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2283 76),Z5640,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u57 Z3022 57),Z6835,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z705,(R Z4371 u93 93),Z705,Z705⟩,⟨Z1753,(R (R Z5159 u20 20) u84 84),Z1753,Z1753⟩,⟨(R Z2448 u127 127),(R Z5740 u102 102),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3357,(R Z6996 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R Z7525 u28 28),(R u65 Z69 65)⟩,⟨(R Z1074 u93 93),Z4628,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2007 71),Z5308,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2732,Z6060,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z340 7),Z3858,(R Z7758 u28 28),(R u7 Z340 7)⟩,⟨(R Z1234 u84 84),Z4993,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2185 u122 122),(R Z5549 u93 93),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2888,(R Z6577 u31 31),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4165 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1585,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1585,Z1585⟩,⟨(R Z2321 u61 61),Z5666,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3103,Z6869,Z3103,Z3103⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4412 u93 93),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u99 Z1803 99),(R (R Z5178 u20 20) u84 84),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u80 Z2487 80),Z5771,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3415,Z7062,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3718,Z7607,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z4684,Z1103,Z1103⟩,⟨Z2044,Z5448,Z2044,Z2044⟩,⟨Z2767,Z6244,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z398 1),Z3881,Z7805,(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5015,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u99 Z2232 99),Z5589,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2928,Z6719,Z2928,Z2928⟩⟩,⟨⟨Z599,(R Z4211 u102 102),Z599,Z599⟩,⟨(R u80 Z1649 80),(R (R Z5123 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 Z2354 62),Z5689,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3202 126),Z6895,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4459,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,(R Z5223 u93 93),Z1836,Z1836⟩,⟨(R u121 Z2535 121),Z5803,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3455,Z7175,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,Z7332,(R u65 Z20 65)⟩,⟨Z909,(R Z4539 u102 102),Z909,Z909⟩,⟨Z1914,(R Z5258 u102 102),Z1914,Z1914⟩,⟨(R (R Z2608 u116 116) u122 122),Z5841,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R Z298 u102 102),Z3762,Z7686,(R Z298 u102 102)⟩,⟨(R u71 Z1161 71),(R (R Z4916 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5494,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2816 126),Z6428,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4092,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1391,(R (R Z5061 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2270,Z5619,Z2270,Z2270⟩,⟨(R u121 Z2960 121),Z6813,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z673 u16 16),(R Z4328 u102 102),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z1723,(R (R (R Z5145 u20 20) u84 84) u102 102),Z1723,Z1723⟩,⟨(R u63 Z2409 63),(R Z5723 u102 102),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3323,(R Z6972 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z7359 u28 28),(R u1 Z40 1)⟩,⟨Z1023,Z4584,Z1023,Z1023⟩,⟨Z1945,Z5289,Z1945,Z1945⟩,⟨(R u52 Z2672 52),Z5988,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3824,Z7724,(R u71 Z322 71)⟩,⟨Z1210,(R Z4970 u93 93),Z1210,Z1210⟩,⟨Z2145,(R Z5526 u93 93),Z2145,Z2145⟩,⟨Z2863,Z6516,Z2863,Z2863⟩⟩,⟨⟨Z519,(R (R Z4140 u20 20) u84 84),Z519,Z519⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5093 u20 20) u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u76 Z2287 76),Z5647,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u57 Z3033 57),(R Z6843 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4380 u93 93) u102 102),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1760 u102 102),(R (R Z5163 u20 20) u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2452 u127 127),(R Z5747 u102 102),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3375,(R Z7005 u31 31),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3675,Z7572,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1078,Z4640,Z1078,Z1078⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5425 u93 93),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R Z2741 u61 61),Z6080,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3863,(R Z7765 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4997,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,(R Z5564 u93 93),Z2189,Z2189⟩,⟨(R u52 Z2897 52),(R Z6592 u31 31),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4172 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2330,Z5672,Z2330,Z2330⟩,⟨(R Z3120 u122 122),Z6874,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4431,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5183 u20 20) u84 84),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u80 Z2493 80),Z5784,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3424,Z7112,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3729,Z7624,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z4704,Z1114,Z1114⟩,⟨Z2053,Z5452,Z2053,Z2053⟩,⟨Z2772,(R Z6256 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z422 65),Z3885,Z7834,(R u65 Z422 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5021,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2242,Z5593,Z2242,Z2242⟩,⟨(R u57 Z2935 57),Z6725,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z611,Z4220,Z611,Z611⟩,⟨(R u1 Z1666 1),(R (R Z5128 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2362 62),Z5694,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6900,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4472 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1846 99),(R Z5229 u93 93),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2544 121),Z5812,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3498,Z7221,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R Z7251 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4508,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1857,Z5237,Z1857,Z1857⟩,⟨Z2556,Z5823,Z2556,Z2556⟩⟩,⟨⟨Z258,Z3738,(R Z7646 u28 28),Z258⟩,⟨(R Z1126 u94 94),(R (R Z4904 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2074,Z5466,Z2074,Z2074⟩,⟨(R u62 Z2783 62),Z6276,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4064,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z5033,Z1369,Z1369⟩,⟨Z2248,(R Z5604 u102 102),Z2248,Z2248⟩,⟨(R u57 Z2941 57),Z6744,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z632,Z4231,Z632,Z632⟩,⟨(R u65 Z1692 65),(R (R Z5133 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2377 126),Z5705,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3303 126),Z6921,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7339,(R u65 Z29 65)⟩,⟨(R Z940 u20 20),Z4556,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,(R Z5264 u102 102),Z1923,Z1923⟩,⟨(R u52 Z2620 52),Z5857,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z307 7),Z3782,(R Z7699 u31 31),(R u7 Z307 7)⟩,⟨(R u71 Z1171 71),Z4924,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R (R Z5510 u93 93) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2831,(R Z6460 u31 31),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z481 76),Z4107,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 Z1424 90),(R (R Z5066 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2276,Z5630,Z2276,Z2276⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6824,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 Z679 80),Z4343,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1734,(R (R Z5151 u20 20) u84 84),Z1734,Z1734⟩,⟨Z2423,(R Z5732 u102 102),Z2423,Z2423⟩,⟨Z3335,(R Z6983 u31 31),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3627,Z7389,(R u65 Z62 65)⟩,⟨Z1049,Z4607,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z5296,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2683 52),Z6016,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3833,(R (R Z7737 u28 28) u31 31),(R u71 Z331 71)⟩,⟨Z1224,Z4981,Z1224,Z1224⟩,⟨Z2162,(R (R Z5535 u93 93) u102 102),Z2162,Z2162⟩,⟨(R Z2876 u127 127),(R Z6545 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4152 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1504 62),(R (R Z5098 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2308,(R Z5656 u102 102),Z2308,Z2308⟩,⟨(R u121 Z3058 121),(R Z6851 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4392 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1792 99),(R (R Z5169 u20 20) u84 84),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2465,Z5757,Z2465,Z2465⟩,⟨Z3384,Z7023,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3696,(R Z7591 u28 28),(R Z164 u20 20)⟩,⟨Z1088,Z4660,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5437,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2748,Z6188,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z367 71),Z3874,(R Z7783 u31 31),(R u71 Z367 71)⟩,⟨(R u90 Z1316 90),(R Z5005 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u99 Z2217 99),(R Z5574 u93 93),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2913,Z6672,Z2913,Z2913⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4184 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z5116 u20 20) u84 84) u102 102),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2342,Z5678,Z2342,Z2342⟩,⟨(R u62 Z3192 62),Z6887,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4440,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1829,(R (R Z5190 u20 20) u84 84),Z1829,Z1829⟩,⟨Z2501,Z5794,Z2501,Z2501⟩,⟨Z3441,(R Z7133 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,(R Z7260 u31 31),(R u1 Z12 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4520 u102 102),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1893,Z5245,Z1893,Z1893⟩,⟨(R u52 Z2572 52),Z5829,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨Z270,Z3753,(R Z7656 u31 31),Z270⟩,⟨(R u7 Z1132 7),(R (R Z4909 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u102 102),Z5474,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 Z2790 62),(R Z6368 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4072,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,Z5040,Z1378,Z1378⟩,⟨Z2256,Z5610,Z2256,Z2256⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6769 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z649 u93 93),Z4240,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5138 u20 20) u84 84) u102 102),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u126 Z2390 126),(R Z5711 u102 102),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3315 u127 127),Z6927,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,Z7348,(R u65 Z33 65)⟩,⟨Z958,Z4567,Z958,Z958⟩,⟨Z1928,Z5271,Z1928,Z1928⟩,⟨(R u99 Z2658 99),Z5864,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z314 7),Z3803,Z7707,(R u7 Z314 7)⟩,⟨Z1182,Z4931,Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R Z5516 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z2843 63),Z6484,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4121 u20 20) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5070 u20 20) u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2280,Z5636,Z2280,Z2280⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6831,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 Z689 80),Z4356,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1741,(R (R Z5155 u20 20) u84 84),Z1741,Z1741⟩,⟨Z2434,(R Z5736 u102 102),Z2434,Z2434⟩,⟨Z3352,(R (R Z6992 u28 28) u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7495,(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),Z4623,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),Z5301,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2723,Z6040,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z335 7),Z3840,(R Z7744 u28 28),(R u7 Z335 7)⟩,⟨(R Z1231 u84 84),Z4989,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2177,(R (R Z5540 u93 93) u102 102),Z2177,Z2177⟩,⟨Z2882,(R Z6560 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4160 u20 20) u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u62 Z1516 62),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2318 u61 61),Z5663,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3071,Z6858,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z751 71),(R Z4407 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1797 99),(R (R Z5174 u20 20) u84 84),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5765,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3390,Z7040,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3712,(R Z7596 u28 28),(R u76 Z185 76)⟩,⟨Z1100,Z4679,Z1100,Z1100⟩,⟨Z2038,Z5445,Z2038,Z2038⟩,⟨Z2761,Z6212,Z2761,Z2761⟩⟩,⟨⟨Z387,Z3878,(R Z7791 u31 31),Z387⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5010 u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u99 Z2224 99),(R Z5582 u93 93),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z2925 u116 116),Z6692,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4200 u93 93),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u80 Z1638 80),(R (R Z5120 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2347,Z5685,Z2347,Z2347⟩,⟨(R u126 Z3197 126),(R Z6891 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z808 80),Z4448,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1833,Z5216,Z1833,Z1833⟩,⟨(R u57 Z2516 57),Z5799,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3447,Z7159,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,Z7314,(R u1 Z16 1)⟩,⟨(R u90 Z899 90),(R Z4528 u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1908,Z5254,Z1908,Z1908⟩,⟨Z2585,Z5838,Z2585,Z2585⟩⟩,⟨⟨(R Z295 u102 102),Z3758,Z7675,(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z4913 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u102 102),Z5482,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z2807 126),(R Z6409 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4087,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1388,(R (R Z5058 u20 20) u84 84),Z1388,Z1388⟩,⟨(R Z2267 u12 12),Z5615,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z2957 121),(R Z6808 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4319,Z657,Z657⟩,⟨Z1712,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1712,Z1712⟩,⟨Z2402,(R Z5715 u102 102),Z2402,Z2402⟩,⟨Z3320,Z6963,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7356 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z4576,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1939,Z5283,Z1939,Z1939⟩,⟨(R u52 Z2668 52),Z5956,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3809,Z7720,(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),Z4960,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),(R Z5523 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2855,(R Z6500 u31 31),Z2855,Z2855⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1452,(R (R Z5090 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u76 Z2284 76),Z5641,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6839 u28 28) u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4372 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R (R Z5160 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2449,(R Z5741 u102 102),Z2449,Z2449⟩,⟨Z3359,(R Z6997 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R Z7533 u31 31),(R u65 Z70 65)⟩,⟨(R Z1075 u93 93),Z4635,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5310,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2735,(R Z6064 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),Z3859,(R Z7759 u28 28),(R u7 Z341 7)⟩,⟨Z1235,Z4994,Z1235,Z1235⟩,⟨(R Z2186 u122 122),(R Z5552 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u52 Z2890 52),(R Z6580 u31 31),(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4167 u20 20) u84 84),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1600 u93 93),(R (R (R Z5107 u20 20) u84 84) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2323,Z5667,Z2323,Z2323⟩,⟨Z3116,Z6870,Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4416 u93 93),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u99 Z1805 99),(R (R Z5179 u20 20) u84 84),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2488,Z5772,Z2488,Z2488⟩,⟨Z3417,Z7089,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3719,Z7609,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z4688,Z1105,Z1105⟩,⟨Z2047,Z5449,Z2047,Z2047⟩,⟨Z2769,Z6245,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z415 65),Z3882,Z7808,(R u65 Z415 65)⟩,⟨Z1341,Z5016,Z1341,Z1341⟩,⟨(R u99 Z2233 99),Z5590,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z2929 u116 116),(R Z6721 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z602,(R Z4212 u102 102),Z602,Z602⟩,⟨(R u80 Z1652 80),(R (R Z5124 u20 20) u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u62 Z2356 62),Z5690,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3207 126),Z6896,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4460,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1837 52),(R (R Z5224 u93 93) u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2538 121),Z5804,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3456,Z7209,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R Z7333 u28 28),(R u65 Z21 65)⟩,⟨(R u90 Z910 90),(R Z4540 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1919 u102 102),(R Z5260 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5847,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z3763,(R (R Z7688 u28 28) u31 31),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R (R Z4917 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z5496,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2825,Z6432,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z477 76),Z4095,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1392,(R (R (R Z5062 u20 20) u84 84) u102 102),Z1392,Z1392⟩,⟨Z2271,Z5623,Z2271,Z2271⟩,⟨(R u121 Z2961 121),Z6815,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z675 u16 16),Z4332,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1724,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1724,Z1724⟩,⟨(R u63 Z2411 63),(R Z5725 u102 102),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3324,(R Z6973 u31 31),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7364 u31 31),(R u1 Z41 1)⟩,⟨Z1027,Z4592,Z1027,Z1027⟩,⟨Z1948,Z5290,Z1948,Z1948⟩,⟨(R u52 Z2674 52),(R Z5992 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3825,Z7729,(R u71 Z324 71)⟩,⟨Z1212,(R Z4971 u93 93),Z1212,Z1212⟩,⟨Z2151,(R Z5529 u93 93),Z2151,Z2151⟩,⟨Z2864,Z6524,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4144 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5094 u20 20) u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u76 Z2288 76),Z5648,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u57 Z3034 57),(R Z6844 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4383 u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1761 u102 102),(R (R Z5165 u20 20) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2453 u127 127),(R Z5748 u102 102),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3376,(R Z7006 u31 31),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3677,(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z4644,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5431,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2743 u61 61),Z6124,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z3864,(R Z7767 u28 28),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4999,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,(R Z5566 u93 93),Z2196,Z2196⟩,⟨(R Z2902 u64 64),(R Z6600 u31 31),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4175 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1604 u127 127),(R (R (R Z5111 u20 20) u84 84) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2332,Z5673,Z2332,Z2332⟩,⟨(R (R Z3121 u116 116) u122 122),Z6878,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4432,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5184 u20 20) u84 84),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u80 Z2495 80),Z5786,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3425,Z7122,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3732,(R Z7633 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,Z4711,Z1115,Z1115⟩,⟨Z2055,(R Z5458 u102 102),Z2055,Z2055⟩,⟨(R u62 Z2774 62),(R Z6260 u31 31),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z424 65),Z3886,Z7836,(R u65 Z424 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5023,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2243,Z5596,Z2243,Z2243⟩,⟨(R u57 Z2936 57),Z6726,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z615,Z4223,Z615,Z615⟩,⟨(R u1 Z1677 1),(R (R Z5129 u20 20) u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2364 62),Z5696,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6908 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4475,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1848 99),(R Z5230 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2547 121),Z5814,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3500,Z7222,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R Z7252 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4515 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u116 116),Z5240,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2560,Z5824,Z2560,Z2560⟩⟩,⟨⟨Z267,Z3739,(R Z7647 u28 28),Z267⟩,⟨(R Z1127 u94 94),(R (R Z4906 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2075,Z5467,Z2075,Z2075⟩,⟨(R u62 Z2786 62),Z6281,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z436,(R Z4067 u93 93),Z436,Z436⟩,⟨Z1372,Z5034,Z1372,Z1372⟩,⟨Z2250,(R Z5606 u102 102),Z2250,Z2250⟩,⟨(R u57 Z2945 57),(R Z6755 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z638,Z4232,Z638,Z638⟩,⟨(R u65 Z1694 65),(R (R Z5134 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2380 126),(R Z5708 u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3304 126),(R Z6922 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,Z7340,(R u65 Z30 65)⟩,⟨(R Z942 u20 20),Z4559,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,(R Z5265 u102 102),Z1925,Z1925⟩,⟨(R u99 Z2651 99),Z5858,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z308 7),Z3799,(R Z7701 u31 31),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z4925,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z5511 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z2836 63),Z6472,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4108,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u76 Z1426 76),(R (R Z5067 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2277 76),Z5632,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6825,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 Z680 80),Z4344,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1735,(R (R Z5152 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2428,(R Z5733 u102 102),Z2428,Z2428⟩,⟨Z3339,Z6986,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7391,(R u65 Z63 65)⟩,⟨Z1053,Z4608,Z1053,Z1053⟩,⟨(R u7 Z1986 7),Z5298,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6020,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3835,(R (R Z7738 u28 28) u31 31),(R u71 Z332 71)⟩,⟨Z1228,Z4982,Z1228,Z1228⟩,⟨Z2164,(R (R Z5536 u93 93) u102 102),Z2164,Z2164⟩,⟨(R Z2877 u127 127),(R Z6548 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z532,(R (R Z4155 u20 20) u84 84),Z532,Z532⟩,⟨(R u62 Z1509 62),(R (R Z5099 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2310,(R Z5659 u102 102),Z2310,Z2310⟩,⟨(R u121 Z3059 121),(R Z6852 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4399 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1793 99),(R (R Z5170 u20 20) u84 84),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2475 u64 64),Z5758,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3385,Z7024,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3707,(R Z7592 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨Z1090,Z4663,Z1090,Z1090⟩,⟨Z2030,Z5441,Z2030,Z2030⟩,⟨Z2755,Z6192,Z2755,Z2755⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3875,(R Z7784 u31 31),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u90 Z1322 90),(R Z5006 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u99 Z2220 99),(R Z5575 u93 93),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2914,Z6677,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z587 76),Z4195,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R Z5117 u20 20) u84 84),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2344,Z5680,Z2344,Z2344⟩,⟨(R u62 Z3193 62),Z6888,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4443,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u52 Z1830 52),(R Z5208 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2507,Z5796,Z2507,Z2507⟩,⟨Z3443,(R Z7139 u31 31),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3524,(R Z7261 u31 31),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R Z4523 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,(R Z5247 u102 102),Z1894,Z1894⟩,⟨(R u52 Z2573 52),Z5832,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨Z287,Z3754,(R Z7657 u31 31),Z287⟩,⟨(R u7 Z1135 7),(R (R (R Z4910 u20 20) u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u102 102),Z5475,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u62 Z2792 62),Z6380,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4080 u102 102),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1379,Z5043,Z1379,Z1379⟩,⟨Z2259,Z5611,Z2259,Z2259⟩,⟨(R u121 Z2954 121),Z6773,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4244,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5139 u20 20) u84 84) u102 102),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u126 Z2393 126),(R Z5712 u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3317,Z6929,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3594,Z7350,(R (R u65 Z34 65) u67 67)⟩,⟨Z961,Z4568,Z961,Z961⟩,⟨Z1931,Z5273,Z1931,Z1931⟩,⟨(R u99 Z2659 99),Z5866,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z315 7),Z3805,Z7708,(R u7 Z315 7)⟩,⟨Z1197,Z4933,Z1197,Z1197⟩,⟨(R u121 Z2123 121),(R Z5519 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2848,Z6492,Z2848,Z2848⟩⟩,⟨⟨Z493,(R (R Z4123 u20 20) u84 84),Z493,Z493⟩,⟨(R u90 Z1433 90),(R (R Z5071 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2281 76),Z5638,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3020 57),Z6833,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z693 80),Z4359,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1746,(R (R Z5157 u20 20) u84 84),Z1746,Z1746⟩,⟨Z2438,(R Z5738 u102 102),Z2438,Z2438⟩,⟨Z3353,(R Z6993 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R Z7502 u28 28),(R u65 Z67 65)⟩,⟨Z1072,Z4624,Z1072,Z1072⟩,⟨(R u7 Z1997 7),Z5303,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2726,Z6056,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z337 7),Z3841,(R Z7754 u28 28),(R u7 Z337 7)⟩,⟨Z1232,(R Z4991 u102 102),Z1232,Z1232⟩,⟨Z2180,(R Z5542 u93 93),Z2180,Z2180⟩,⟨(R u52 Z2884 52),(R Z6568 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4163 u20 20) u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u62 Z1520 62),(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2319 u61 61),Z5664,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u52 Z3079 52),Z6859,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4408 u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u99 Z1799 99),(R (R Z5175 u20 20) u84 84),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2482,Z5768,Z2482,Z2482⟩,⟨Z3412,(R Z7044 u31 31),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3713,(R Z7599 u31 31),(R (R Z190 u67 67) u84 84)⟩,⟨Z1101,Z4680,Z1101,Z1101⟩,⟨Z2041,Z5446,Z2041,Z2041⟩,⟨Z2764,Z6216,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R Z7793 u31 31),(R u1 Z389 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5013,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u99 Z2226 99),(R Z5587 u102 102),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z2926 u116 116),Z6708,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4203,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u80 Z1640 80),(R (R Z5121 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2348,Z5687,Z2348,Z2348⟩,⟨(R u126 Z3198 126),(R Z6892 u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z811,Z4455,Z811,Z811⟩,⟨(R u52 Z1834 52),Z5220,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2518 57),Z5800,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3451,Z7160,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3534,(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨(R u90 Z907 90),(R Z4531 u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1909,Z5255,Z1909,Z1909⟩,⟨Z2596,Z5839,Z2596,Z2596⟩⟩,⟨⟨(R Z296 u102 102),Z3759,Z7677,(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z4914 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R u126 Z2809 126),(R Z6412 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4088,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1389,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1389,Z1389⟩,⟨(R Z2268 u12 12),Z5617,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u121 Z2958 121),Z6810,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z659,Z4324,Z659,Z659⟩,⟨Z1713,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1713,Z1713⟩,⟨(R u63 Z2404 63),(R Z5717 u102 102),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7357 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z4579,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1940,Z5285,Z1940,Z1940⟩,⟨(R u52 Z2669 52),Z5968,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3818,Z7722,(R u71 Z320 71)⟩,⟨Z1206,(R Z4966 u93 93),Z1206,Z1206⟩,⟨Z2131,(R Z5524 u93 93),Z2131,Z2131⟩,⟨Z2857,Z6512,Z2857,Z2857⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1455,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1455,Z1455⟩,⟨Z2285,Z5643,Z2285,Z2285⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6840 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4375 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R (R Z5161 u20 20) u84 84),Z1758,Z1758⟩,⟨(R Z2450 u127 127),(R Z5743 u102 102),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3372,(R Z7003 u31 31),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R Z7535 u31 31),(R u65 Z71 65)⟩,⟨Z1076,Z4636,Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z5418 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2738,(R Z6065 u31 31),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z344 7),Z3860,(R Z7760 u28 28),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),Z4995,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u122 122),(R Z5557 u93 93),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u52 Z2891 52),(R Z6584 u31 31),(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4168 u20 20) u84 84),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5108 u20 20) u84 84) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2325,Z5668,Z2325,Z2325⟩,⟨(R (R Z3118 u116 116) u122 122),Z6871,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4427 u102 102),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u99 Z1808 99),(R (R Z5180 u20 20) u84 84),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u80 Z2489 80),Z5776,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3420,(R Z7097 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3722,Z7618,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z4696,Z1108,Z1108⟩,⟨Z2048,Z5450,Z2048,Z2048⟩,⟨Z2770,Z6248,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z418 65),Z3883,Z7809,(R u65 Z418 65)⟩,⟨Z1355,Z5018,Z1355,Z1355⟩,⟨(R u99 Z2235 99),Z5591,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z2930 u116 116),(R Z6722 u31 31),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z605,Z4215,Z605,Z605⟩,⟨(R Z1654 u94 94),(R (R Z5125 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2358 62),Z5691,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6897,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z828 1),Z4464,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1838 52),(R Z5225 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2541 121),Z5805,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3458,(R Z7217 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R Z7334 u31 31),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R Z4543 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5261 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2611 u122 122),Z5848,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3776,(R Z7689 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R Z4918 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),Z5497,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2826,Z6440,Z2826,Z2826⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4096,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1393,(R (R Z5063 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u76 Z2272 76),Z5625,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z2962 121),(R Z6820 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z676 u16 16),Z4336,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1726,(R (R Z5148 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u63 Z2413 63),(R Z5726 u102 102),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3325,Z6974,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7365 u31 31),(R u1 Z42 1)⟩,⟨Z1032,Z4595,Z1032,Z1032⟩,⟨Z1949,Z5292,Z1949,Z1949⟩,⟨(R u52 Z2677 52),(R Z5996 u31 31),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3826,(R (R Z7733 u28 28) u31 31),(R u71 Z325 71)⟩,⟨Z1217,(R Z4973 u93 93),Z1217,Z1217⟩,⟨Z2157,(R Z5530 u93 93),Z2157,Z2157⟩,⟨(R Z2872 u127 127),Z6532,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R Z4147 u20 20) u84 84) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5095 u20 20) u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2289,Z5650,Z2289,Z2289⟩,⟨(R u121 Z3046 121),(R Z6845 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4384 u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1762,(R (R Z5166 u20 20) u84 84),Z1762,Z1762⟩,⟨Z2454,(R Z5750 u102 102),Z2454,Z2454⟩,⟨Z3378,Z7010,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7582,Z141⟩,⟨Z1080,Z4651,Z1080,Z1080⟩,⟨(R u71 Z2019 71),Z5433,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2744 u61 61),(R Z6136 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z3866,(R Z7770 u31 31),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5000,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2202,(R Z5570 u93 93),Z2202,Z2202⟩,⟨Z2907,Z6656,Z2907,Z2907⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4176 u20 20) u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5112 u20 20) u84 84) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2334,Z5674,Z2334,Z2334⟩,⟨(R (R Z3123 u116 116) u122 122),Z6880,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u80 Z798 80),Z4435,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5185 u20 20) u84 84),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u80 Z2498 80),Z5789,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3427,(R (R Z7128 u28 28) u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3733,(R Z7634 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z4712,Z1118,Z1118⟩,⟨Z2062,(R Z5459 u102 102),Z2062,Z2062⟩,⟨(R u62 Z2777 62),Z6269,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4051 u20 20) u84 84),Z7845,(R u65 Z427 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5027,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2244,(R Z5598 u102 102),Z2244,Z2244⟩,⟨(R u57 Z2937 57),Z6727,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z621,Z4224,Z621,Z621⟩,⟨(R u1 Z1678 1),(R (R Z5130 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2365 62),Z5700,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6911,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z847 65),Z4480,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1849 99),(R Z5233 u93 93),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u121 Z2548 121),Z5817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3501,Z7232,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R Z7256 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4516 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5241,Z1871,Z1871⟩,⟨(R u52 Z2561 52),Z5825,(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨Z268,Z3741,(R Z7654 u31 31),Z268⟩,⟨(R Z1128 u94 94),(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,Z5468,Z2076,Z2076⟩,⟨(R u62 Z2787 62),Z6284,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z440,(R Z4068 u93 93),Z440,Z440⟩,⟨Z1373,Z5036,Z1373,Z1373⟩,⟨Z2253,Z5608,Z2253,Z2253⟩,⟨(R u57 Z2946 57),Z6756,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4236,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),(R (R Z5135 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2384 126),(R Z5709 u102 102),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3305 126),(R Z6923 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7342,(R u65 Z31 65)⟩,⟨Z943,Z4560,Z943,Z943⟩,⟨Z1926,(R Z5266 u102 102),Z1926,Z1926⟩,⟨(R u99 Z2655 99),Z5860,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z309 7),Z3800,(R Z7702 u31 31),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z4926 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5514 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2839 63),Z6476,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u90 Z483 90),Z4112,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1427,(R (R Z5068 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u76 Z2278 76),Z5633,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 Z682 80),Z4347,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1736,(R (R Z5153 u20 20) u84 84),Z1736,Z1736⟩,⟨Z2429,(R Z5734 u102 102),Z2429,Z2429⟩,⟨Z3341,Z6987,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7396,(R u65 Z64 65)⟩,⟨Z1056,Z4611,Z1056,Z1056⟩,⟨(R u7 Z1987 7),Z5299,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6029,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3837,(R (R Z7740 u28 28) u31 31),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1229 u84 84),Z4984,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,(R (R Z5537 u93 93) u102 102),Z2171,Z2171⟩,⟨Z2878,(R Z6552 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z535,(R (R Z4156 u20 20) u84 84),Z535,Z535⟩,⟨(R u62 Z1510 62),(R (R Z5100 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2313,(R Z5660 u102 102),Z2313,Z2313⟩,⟨(R u121 Z3060 121),(R Z6853 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4400 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1794 99),(R (R Z5172 u20 20) u84 84),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5759,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3386,Z7030,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3708,(R Z7593 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨Z1095,Z4664,Z1095,Z1095⟩,⟨Z2032,(R Z5443 u102 102),Z2032,Z2032⟩,⟨Z2757,(R Z6196 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3876,(R Z7786 u31 31),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u90 Z1328 90),(R Z5007 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2221,(R Z5579 u93 93),Z2221,Z2221⟩,⟨Z2920,Z6680,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z588 76),Z4196,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5118 u20 20) u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2345,Z5681,Z2345,Z2345⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6889,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4444,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1831,Z5209,Z1831,Z1831⟩,⟨(R u57 Z2509 57),Z5797,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3445,Z7146,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3525,Z7266,(R u1 Z14 1)⟩,⟨(R u90 Z895 90),(R Z4524 u102 102),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1895,Z5248,Z1895,Z1895⟩,⟨(R u52 Z2576 52),Z5833,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z290,Z3756,(R Z7659 u31 31),Z290⟩,⟨(R u7 Z1139 7),(R (R Z4911 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2080 u102 102),Z5478,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z2800 126),Z6404,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4083,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1384,Z5044,Z1384,Z1384⟩,⟨(R Z2264 u12 12),Z5612,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z2955 121),Z6775,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4248,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1703 65),(R (R (R Z5140 u20 20) u84 84) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2396 u102 102),(R Z5713 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3318,Z6931,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R Z7353 u28 28) u31 31),Z35⟩,⟨(R (R Z964 u67 67) u84 84),Z4572,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1934,Z5275,Z1934,Z1934⟩,⟨(R Z2661 u116 116),Z5869,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3806,Z7718,(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),Z4935,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2125 121),(R (R Z5521 u93 93) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2852,(R Z6496 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z509,(R (R Z4124 u20 20) u84 84),Z509,Z509⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2282,Z5639,Z2282,Z2282⟩,⟨(R u57 Z3021 57),Z6834,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4360,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1752,(R (R Z5158 u20 20) u84 84),Z1752,Z1752⟩,⟨Z2440,(R Z5739 u102 102),Z2440,Z2440⟩,⟨Z3355,(R Z6995 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,Z7506,(R u65 Z68 65)⟩,⟨(R Z1073 u93 93),Z4627,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1998 u35 35),Z5307,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2731,Z6057,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z338 7),Z3854,(R Z7755 u28 28),(R u7 Z338 7)⟩,⟨(R Z1233 u84 84),Z4992,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2183 u122 122),(R Z5544 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u52 Z2885 52),(R Z6572 u31 31),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4164 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1584,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1584,Z1584⟩,⟨(R Z2320 u61 61),Z5665,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6860,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z787 80),(R Z4411 u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u99 Z1802 99),(R (R Z5176 u20 20) u84 84),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u80 Z2484 80),Z5770,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3413,Z7047,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z194,Z3716,(R Z7602 u31 31),Z194⟩,⟨Z1102,Z4683,Z1102,Z1102⟩,⟨Z2042,Z5447,Z2042,Z2042⟩,⟨Z2766,Z6224,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z392 1),Z3880,Z7803,(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5014,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u99 Z2230 99),Z5588,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2927 u116 116),Z6713,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u76 Z596 76),Z4204,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u80 Z1642 80),(R (R Z5122 u20 20) u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 Z2351 62),Z5688,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3201 126),Z6893,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4456,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1835 52),(R Z5222 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u57 Z2521 57),Z5802,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3452,Z7162,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z7326,(R u1 Z18 1)⟩,⟨(R u90 Z908 90),(R Z4532 u102 102),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1911,Z5256,Z1911,Z1911⟩,⟨(R (R Z2607 u116 116) u122 122),Z5840,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R Z297 u102 102),Z3760,Z7679,(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z4915 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5492,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2813 126),(R Z6416 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z473,Z4091,Z473,Z473⟩,⟨Z1390,(R (R Z5060 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2269,Z5618,Z2269,Z2269⟩,⟨(R u121 Z2959 121),Z6812,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z660,(R Z4327 u102 102),Z660,Z660⟩,⟨Z1717,(R (R (R Z5144 u20 20) u84 84) u102 102),Z1717,Z1717⟩,⟨(R u63 Z2407 63),(R Z5718 u102 102),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3322,Z6966,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7358 u28 28),(R u1 Z39 1)⟩,⟨(R Z969 u67 67),Z4580,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1943,Z5286,Z1943,Z1943⟩,⟨(R u52 Z2671 52),Z5984,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3823,Z7723,(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),(R Z4967 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,(R Z5525 u93 93),Z2136,Z2136⟩,⟨Z2858,Z6513,Z2858,Z2858⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4139 u20 20) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1464,(R (R Z5092 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u76 Z2286 76),Z5644,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6842 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4379 u93 93) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u102 102),(R (R Z5162 u20 20) u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2451 u127 127),(R Z5744 u102 102),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3373,(R Z7004 u31 31),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3672,(R Z7568 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z4639,Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5419 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2740 u61 61),(R Z6068 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z3861,(R Z7763 u28 28),(R u71 Z361 71)⟩,⟨(R u57 Z1251 57),Z4996,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2188 u122 122),(R Z5562 u93 93),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2894,(R Z6588 u31 31),Z2894,Z2894⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4171 u20 20) u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2326,Z5670,Z2326,Z2326⟩,⟨(R (R Z3119 u116 116) u122 122),Z6873,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4428 u102 102),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5181 u20 20) u84 84),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u80 Z2490 80),Z5777,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3422,Z7101,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3725,Z7619,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,Z4700,Z1112,Z1112⟩,⟨Z2052,Z5451,Z2052,Z2052⟩,⟨Z2771,Z6252,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z421 65),Z3884,Z7833,(R u65 Z421 65)⟩,⟨Z1361,Z5019,Z1361,Z1361⟩,⟨Z2238,Z5592,Z2238,Z2238⟩,⟨(R u57 Z2933 57),Z6723,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z609,Z4216,Z609,Z609⟩,⟨Z1659,(R (R (R Z5127 u20 20) u84 84) u102 102),Z1659,Z1659⟩,⟨(R u62 Z2360 62),Z5693,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u63 Z3228 63),Z6898,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4471 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1845 99),(R Z5228 u93 93),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u121 Z2542 121),Z5811,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3491,Z7219,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7337,(R u65 Z23 65)⟩,⟨Z917,(R Z4544 u102 102),Z917,Z917⟩,⟨(R Z1921 u102 102),(R Z5262 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2612 u116 116) u122 122),Z5850,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3778,(R Z7691 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z4919 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z5504,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2827 63),Z6452,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u76 Z479 76),Z4099,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 Z1421 90),(R (R Z5064 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2273,Z5626,Z2273,Z2273⟩,⟨(R u121 Z2963 121),Z6821,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z677,Z4339,Z677,Z677⟩,⟨Z1729,(R (R Z5149 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u63 Z2415 63),(R Z5729 u102 102),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7383,(R u1 Z43 1)⟩,⟨Z1038,Z4596,Z1038,Z1038⟩,⟨Z1950,Z5294,Z1950,Z1950⟩,⟨(R u52 Z2678 52),Z6008,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3829,(R (R Z7735 u28 28) u31 31),(R u71 Z326 71)⟩,⟨Z1222,(R Z4977 u93 93),Z1222,Z1222⟩,⟨Z2159,(R (R Z5532 u93 93) u102 102),Z2159,Z2159⟩,⟨(R Z2873 u127 127),(R (R Z6533 u28 28) u31 31),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4148 u20 20) u84 84) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1472 u61 61),(R (R Z5096 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2295,(R Z5653 u102 102),Z2295,Z2295⟩,⟨(R u121 Z3047 121),(R Z6848 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4388 u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1763 u102 102),(R (R Z5167 u20 20) u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2455,Z5754,Z2455,Z2455⟩,⟨Z3380,Z7011,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3689,(R (R Z7588 u28 28) u31 31),(R (R Z162 u12 12) u20 20)⟩,⟨Z1082,Z4652,Z1082,Z1082⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5434,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z2745 u61 61),Z6172,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3868,(R Z7772 u31 31),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1276 121),(R Z5002 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u35 35),(R Z5572 u93 93),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2908,Z6661,Z2908,Z2908⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4180 u20 20) u84 84),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1606,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1606,Z1606⟩,⟨Z2336,Z5676,Z2336,Z2336⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6884,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4436,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5187 u20 20) u84 84),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u80 Z2499 80),Z5790,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3428,(R Z7131 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3735,Z7637,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z4716,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2064,(R Z5462 u102 102),Z2064,Z2064⟩,⟨(R u62 Z2780 62),Z6272,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4052 u20 20) u84 84),Z7847,(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),Z5029,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,(R Z5601 u102 102),Z2245,Z2245⟩,⟨(R u57 Z2939 57),(R Z6738 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z625,Z4227,Z625,Z625⟩,⟨(R Z1680 u35 35),(R (R Z5131 u20 20) u84 84),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u62 Z2367 62),Z5702,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3301 126),Z6919,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4491,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1851 99),Z5235,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u121 Z2550 121),Z5820,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3503,(R Z7239 u31 31),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35714 ok35714)
