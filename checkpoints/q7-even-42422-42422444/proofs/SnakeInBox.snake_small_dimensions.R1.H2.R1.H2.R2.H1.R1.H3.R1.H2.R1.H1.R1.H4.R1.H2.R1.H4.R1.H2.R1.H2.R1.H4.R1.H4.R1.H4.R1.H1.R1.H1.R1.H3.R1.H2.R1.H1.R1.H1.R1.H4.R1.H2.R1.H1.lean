import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s38531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1044919782925336602) (lf 57349)) (node (lf 18144022470681) (lf 7822257240352062128152) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744817) (lf 1008918478931623990) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018385) (lf 1130494776941264932) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 106507) (lf 3187075) (lf 11409227818) (lf 106507)) (node (lf 10847144912192639614982) (lf 12080021532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 109964048269376) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908937) (lf 5903624711100845686792) (lf 1908937) (lf 1908937))) (node (node (lf 1812127763) (lf 900818890849321012) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 126452293746716) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 14631403610) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712122600) (lf 7453232280287582666764) (lf 16712122600) (lf 16712122600))) (node (node (lf 10330573015638421454868) (lf 981901276328181844) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1107986125593821334) (lf 918839889179967540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426865737) (lf 16845438984) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 1044916484390453268) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3342673) (lf 122056528871456) (lf 1335435)) (node (lf 106113677910169) (lf 8265042148516679974936) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 126456051843126) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714698912) (lf 137999850078246) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 918813498284261508) (lf 900803497686532120) (lf 909823887658270768) (lf 918813498284261508)) (node (lf 15637815461) (lf 954865381221548060) (lf 15637815461) (lf 15637815461)) (node (lf 1486237360290619402) (lf 9150548936441364922432) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7449944145) (lf 720650713075810312) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801155093) (lf 1008906381418037302) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460911) (lf 1008911881190768704) (lf 12953460911) (lf 12953460911)) (node (lf 6107586627) (lf 8265123246295321624660) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563509310) (lf 8781559983183671934988) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50029725442067) (lf 119856096591962) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227824150619963546) (lf 1008918478797406260) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558295504352788506) (lf 16845471756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244321) (lf 765694405930991638) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 130852890460196) (lf 4630814725)) (node (lf 2886000675) (lf 9150539907251877609496) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 9150485882748046737466) (lf 13490495683) (lf 13490495683)) (node (lf 15637979301) (lf 1130517867491098672) (lf 15637979301) (lf 15637979301))) (node (node (lf 1302667) (lf 105562444922908) (lf 130855440597066) (lf 1302667)) (node (lf 6862972516324592599178) (lf 105561572507676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 13691846728) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 130851011411976) (lf 2023603) (lf 2023603))) (node (node (lf 954862087049461892) (lf 1116994970222805003) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388643) (lf 14362706006) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 123159664394326) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3482023) (lf 7010483405318030360596) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 900803493189877784) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956079) (lf 981883683269722164) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 8781559988681230073878) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852209157) (lf 3457383) (lf 114360350015526) (lf 40133852209157)) (node (lf 1351843) (lf 1035911485635477528) (lf 1351843) (lf 1351843)) (node (lf 15503909065) (lf 8265123232001670463546) (lf 15503909065) (lf 15503909065)) (node (lf 16040911015) (lf 1130525565012131902) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436088337) (lf 100067101990966) (lf 999903577189843006) (lf 5436088337)) (node (lf 792728653582860428) (lf 1035944469373550620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 123158724870216) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 82472767504396) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003801809042) (lf 1116998270033264704) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 846776247694688404) (lf 8043600170231632674868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14967038103) (lf 1035951068054077536) (lf 14967038103) (lf 14967038103)) (node (lf 3162383) (lf 792714904183635988) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 7822230218754297856024) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 9150422830154240180278) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658228184424664186910) (lf 1130507970409906202) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3359035) (lf 765696604954247194) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 738678305724858400) (lf 155655)) (node (lf 53328528777241) (lf 9150422813661565763608) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231151792) (lf 8265096208204882935862) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1585320401457315920) (lf 1130507971080994852) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155211) (lf 3383707) (lf 909820589123387434) (lf 1155211)) (node (lf 12282355879) (lf 864791188308672540) (lf 12282355879) (lf 12282355879)) (node (lf 13490495625) (lf 981896881838440512) (lf 13490495625) (lf 13490495625)) (node (lf 7449927759) (lf 5682272789415183171592) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 12080021511) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 900818893063913524) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 1117015866581385312) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105595) (lf 7453277316283856453644) (lf 2105595) (lf 2105595))) (node (node (lf 84122774184073) (lf 116556688949259) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 8486367063997741006900) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287234073) (lf 137997836812296) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162395) (lf 7453178242589612261398) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3490133) (lf 882793493800976416) (lf 1597603)) (node (lf 123705863905425) (lf 954875281389813784) (lf 123705863905425) (lf 123705863905425)) (node (lf 1859779) (lf 1116992771602710582) (lf 1859779) (lf 1859779)) (node (lf 1153045214430625952) (lf 1130500274902138922) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 139275) (lf 10200743947) (lf 1071953475720118320) (lf 139275)) (node (lf 127555161342116) (lf 12482723868) (lf 127555161342116) (lf 127555161342116)) (node (lf 8043708269824413548682) (lf 981890280339488832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 860209) (lf 8781397851398063046664) (lf 860209) (lf 860209))) (node (node (lf 83417800140907063963435012) (lf 100064014286859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 864788446912544912) (lf 954873083708735560) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 981901275455766612) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 5682272796012252938260) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 123153758814219) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 7896161325630509187124) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 1130525561656688652) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 104463671476246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3211615) (lf 8781532974780047196196) (lf 13221568645)) (node (lf 11476967587) (lf 9150548914451132366872) (lf 11476967587) (lf 11476967587)) (node (lf 117111747322053) (lf 1008918479200059450) (lf 117111747322053) (lf 117111747322053)) (node (lf 15168209060) (lf 1130534360165761072) (lf 15168209060) (lf 15168209060))) (node (node (lf 1695903) (lf 119852807454731) (lf 14898937944) (lf 1695903)) (node (lf 837765199679471754) (lf 13422362652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990904631520952460) (lf 8265096218100487585864) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 7453367386077380771848) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 102263910547514) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 14631141466) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120960574963908) (lf 136353804124246) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178761) (lf 8560009907512451268628) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 10200776728) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216705591) (lf 126455917625396) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 1130507970141470742) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 87971265249306) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3359091) (lf 130853024677926) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 116559775957020) (lf 12148121765) (lf 12148121765)) (node (lf 126458200129730) (lf 123157785346106) (lf 126458200129730) (lf 126458200129730)) (node (lf 8121032807) (lf 1130517869235929162) (lf 8121032807) (lf 8121032807))) (node (node (lf 11879456909) (lf 117659287601163) (lf 8781587038866296668234) (lf 11879456909)) (node (lf 1433647) (lf 1008923970718318620) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1035937873914544200) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870386419851410) (lf 954873077803057159) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638307581975) (lf 819754096684089396) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 136354877866086) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 111060607123476) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 8486313005409049673752) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299262110) (lf 8043645207327418089526) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195735) (lf 1130534358689366042) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 111061009776666) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 747685504979615776) (lf 548883)) (node (lf 35736342700049) (lf 8043645190834743672856) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620096835744) (lf 8486466144289054965814) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 123710025212113) (lf 1130534359360454692) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155085) (lf 3539327) (lf 1071950177185234986) (lf 1155085)) (node (lf 1035927981531652258) (lf 981884780365135900) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455598217) (lf 1117004870659801152) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040902862) (lf 8559964864919107715080) (lf 16040902862) (lf 16040902862))) (node (node (lf 12013756563) (lf 98964502642699) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 1116991675178090548) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 16644669560) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 9395961868) (lf 2105533) (lf 2105533))) (node (node (lf 720660063086346376) (lf 14362435670) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814563866) (lf 7822320306140008218676) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 103972048137830297584074776) (lf 1130484879725854732) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293467) (lf 87970996813846) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 8560199065293870940192) (lf 1409359877)) (node (lf 1008894837821472912) (lf 13691453464) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734143692867) (lf 8043645209526441345082) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892579) (lf 1130517867088445482) (lf 1892579) (lf 1892579))) (node (node (lf 385031) (lf 11542953995) (lf 130854635290686) (lf 385031)) (node (lf 1400875) (lf 112163071459356) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 126456722931776) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 7453277314084833198088) (lf 974931) (lf 974931))) (node (node (lf 117110136283283) (lf 112162669420602) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 119860459044954) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 126458065109076) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 84672327663636) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 16644137080) (lf 120409073901723) (lf 120409073901723)) (node (lf 864795044787683500) (lf 116560312827956) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 9224371956933029675210) (lf 1130494775867523092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 127553416003606) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 93469628776486) (lf 11074183301)) (node (lf 12013854883) (lf 119856968712216) (lf 12013854883) (lf 12013854883)) (node (lf 13490495621) (lf 7896161328929044070458) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012188368994) (lf 2056280) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1140957193) (lf 229383) (lf 130857453863016) (lf 1140957193)) (node (lf 103915460059301) (lf 123158993305628) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 8043744296414825070664) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 8781559980984648679432) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 981890277923356683) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 126455380951142) (lf 169328347856932) (lf 169328347856932)) (node (lf 120960574849172) (lf 123159932829786) (lf 120960574849172) (lf 120960574849172)) (node (lf 3293449) (lf 91269397528596) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305586188) (lf 900814493675225112) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 96114251527134608588390430) (lf 7084387493895012302902) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701911) (lf 1130525562327777302) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 90170288537626) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10268778629) (lf 3252619) (lf 909818390100131878) (lf 10268778629)) (node (lf 1351813) (lf 837768490630152220) (lf 1351813) (lf 1351813)) (node (lf 48933703852101) (lf 136351925076026) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712016103) (lf 138002668650576) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940553) (lf 1409035) (lf 8781695128555888640080) (lf 14026940553)) (node (lf 7449485359) (lf 14630469660) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 981901280690258004) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 693631314334793740) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 13422911560) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 7822257255745224917044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 1130480481410842632) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 130851816718356) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 6863008534118911098904) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 9150449851752004452406) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 1130500274231050272) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309887) (lf 130852219371546) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7453277327278972731424) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 864774699795087384) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570650179) (lf 9150566945342316298294) (lf 5570650179) (lf 5570650179)) (node (lf 141302345490593) (lf 1130507971215212582) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1206980094371930122) (lf 94568200732683) (lf 130853695766576) (lf 1206980094371930122)) (node (lf 11879637129) (lf 100064014286876) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 116561118134336) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 693629115311538184) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46731190509587) (lf 112162400985142) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362477585) (lf 981886984891613242) (lf 4362477585) (lf 4362477585)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 69826975096895) (lf 855760900920426508) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 87971199090824) (lf 14630469643) (lf 87971199090824) (lf 87971199090824)) (node (lf 102816351084699) (lf 109963242962996) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 738672808166719510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 91270471270436) (lf 2483134469)) (node (lf 1335331) (lf 8043735262827291246616) (lf 1335331) (lf 1335331)) (node (lf 1459212463387459588) (lf 864793391492759610) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15504007331) (lf 1130534359763107882) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187979) (lf 100059182235659) (lf 114362765934666) (lf 1187979)) (node (lf 10994520702000933650442) (lf 1008911876090232860) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849485) (lf 1116998269160849472) (lf 121509793849485) (lf 121509793849485)) (node (lf 1666396739890462770) (lf 111059801817096) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283269) (lf 12482723847) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 981901278542774356) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 1117009264277127252) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 8559982885914686996500) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952621706) (lf 94568200765464) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 69823350956091) (lf 8265123228703135580212) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956382669815962) (lf 1130534358286712852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 8560145016600784257046) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3490145) (lf 792724799788285990) (lf 73735)) (node (lf 1315079680977813508) (lf 123155503644696) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14295801989) (lf 9150539925943575281722) (lf 14295801989) (lf 14295801989)) (node (lf 15638257831) (lf 1130511271360757822) (lf 15638257831) (lf 15638257831))) (node (node (lf 2214731785) (lf 8455946251) (lf 909831584239665214) (lf 2214731785)) (node (lf 97318390243469) (lf 13691240476) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 963880279876485192) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 81373255860236) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782161559) (lf 1008911878976176192) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 7084369478396991160372) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788950) (lf 1035947769519194202) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244301) (lf 7453250299084138692628) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 1116987275789402136) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 7896044233139708969014) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 1130494776270176282) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 747682206444732442) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13490069641) (lf 3449251) (lf 1071947978161979430) (lf 13490069641)) (node (lf 12148056197) (lf 954862082686615580) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 7822320312737077985344) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 138004682096728) (lf 16712016103) (lf 16712016103))) (node (node (lf 7674638256168252833928) (lf 819754097556504628) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 15033171996) (lf 4228243495) (lf 4228243495)) (node (lf 5436416017) (lf 1117009269511618644) (lf 5436416017) (lf 5436416017)) (node (lf 206716307046488) (lf 7453205258689818394636) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 18143619751945) (lf 1671179) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322647) (lf 102266661453876) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 1130493675550572552) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211543) (lf 909808494495481876) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 819738703521300504) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 109963377180726) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926708908190) (lf 1130517866417356832) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 8191210137324945391642) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 1071941381092212762) (lf 155653)) (node (lf 53330676293663) (lf 7896044216647034552344) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557105825) (lf 13691699254) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690018337) (lf 1130496975964553252) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 221195) (lf 3219847) (lf 127554758180906) (lf 221195)) (node (lf 10847144912193109417990) (lf 1116991671687872540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532535098593320968) (lf 9150485886046581620800) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16712016073) (lf 81372987424776) (lf 16712016073) (lf 16712016073))) (node (node (lf 10134659219) (lf 954862086377865268) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 16643981340) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 1117012568046501978) (lf 123709085556937) (lf 123709085556937)) (node (lf 17181909224) (lf 93467883945996) (lf 17181909224) (lf 17181909224))) (node (node (lf 10330573015638421454856) (lf 1008922874092453972) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1107989974220062870) (lf 7822284277342989189172) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48933972287513) (lf 1130507969201946632) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424537) (lf 1071938082557329428) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3375445) (lf 127554087092256) (lf 1597579)) (node (lf 123705863954585) (lf 109961363914776) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 1035927978309894198) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564941984) (lf 1130525563401519142) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7527046280383705464964) (lf 954846693215076376) (lf 8191264192615101841456) (lf 7527046280383705464964)) (node (lf 15637717129) (lf 981886979388424220) (lf 15637717129) (lf 15637717129)) (node (lf 12175256455500754599946) (lf 8265123235300205346880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449944113) (lf 8781388844198808289288) (lf 7449944113) (lf 7449944113))) (node (node (lf 46731190509573) (lf 12214255627) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953460909) (lf 12886310976) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 8486484175180238897236) (lf 6107586579) (lf 6107586579)) (node (lf 1720444884026638398) (lf 936825694213242892) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 50031738724379) (lf 15033171979) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 13691682868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765570287405265141786) (lf 1130507969470382092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277089) (lf 8560054944608236683286) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 7453340379872779288612) (lf 9463472261)) (node (lf 3422871587) (lf 954846692342661144) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 900822188511789114) (lf 117111747289283) (lf 117111747289283)) (node (lf 15571108036) (lf 138000521166896) (lf 15571108036) (lf 15571108036))) (node (node (lf 1433739) (lf 109960491499548) (lf 13959364688) (lf 1433739)) (node (lf 783720904639398026) (lf 112163608395804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989769924) (lf 1117004871196672072) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056419) (lf 7453340364479616499720) (lf 2056419) (lf 2056419))) (node (node (lf 954862087250813060) (lf 1116994971498381370) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282388627) (lf 1117010366875762774) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 9150593984532266614870) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3514795) (lf 7453205263087864905748) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 954846689523630104) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 123157382692916) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 1130496975025029142) (lf 15101305037) (lf 15101305037)) (node (lf 3326251) (lf 936831191771381782) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 11140792358) (lf 40133852274697)) (node (lf 99517413499043) (lf 136349643374616) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503909059) (lf 119859250413626) (lf 15503909059) (lf 15503909059)) (node (lf 16577781927) (lf 1130531062570352702) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219409) (lf 102266124582923) (lf 1044939574134636606) (lf 5436219409)) (node (lf 846773498580123788) (lf 14227767324) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 9150593976835685220424) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 7453160222693544607756) (lf 7986798647) (lf 7986798647))) (node (node (lf 963857191877664914) (lf 105561572507659) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 103366241058964) (lf 8264961099116549947444) (lf 103366241058964) (lf 103366241058964)) (node (lf 16577650839) (lf 136354475212896) (lf 16577650839) (lf 16577650839)) (node (lf 3211535) (lf 8560081965106489327636) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 7896017195049270280216) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 837769594705231926) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 105785658228184424664121374) (lf 1130514567479771162) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 7453277323980437848090) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286727) (lf 3342661) (lf 91270202834976) (lf 286727)) (node (lf 35736342732817) (lf 837753102030815256) (lf 35736342732817) (lf 35736342732817)) (node (lf 1153027620231151776) (lf 116560447045686) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1585320401457315872) (lf 1130514568150859812) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1269899) (lf 3408255) (lf 936842186887659562) (lf 1269899)) (node (lf 15503646887) (lf 900819985864507420) (lf 15503646887) (lf 15503646887)) (node (lf 15638077641) (lf 1008918479602712640) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 6493929528659879837704) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 12080021515) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 954862088592457780) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 123158993551456) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056413) (lf 792710506137124876) (lf 2056413) (lf 2056413))) (node (node (lf 88520954929289) (lf 116557561708628) (lf 88520954929289) (lf 88520954929289)) (node (lf 32439015923739) (lf 105565196386356) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769369) (lf 1130525561388253192) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195163) (lf 693636811892932630) (lf 3195163) (lf 3195163)))) (node (node (node (lf 873787397950750852) (lf 3539285) (lf 7674755349754201849888) (lf 873787397950750852)) (node (lf 123708011454617) (lf 981896879154085912) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161633475) (lf 7379562422871689527354) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 16845717546) (lf 1859683) (lf 1859683))) (node (node (lf 139271) (lf 10201686040) (lf 111063425695806) (lf 139271)) (node (lf 127554490237064) (lf 1116994970222805020) (lf 127554490237064) (lf 127554490237064)) (node (lf 927853687049044106) (lf 8486511185782886891584) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 663601) (lf 93467615510536) (lf 663601) (lf 663601))) (node (node (lf 83418980732527781374738436) (lf 100064887291958) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 13423181896) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)) (node (lf 141303889002688) (lf 5903633724897170210836) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 85232590831888008332066826) (lf 15435874315) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559221) (lf 8043735278220454035508) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066907) (lf 1130534357749841932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 111060741341206) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 909817290588504100) (lf 10000375941)) (node (lf 12013838499) (lf 963853891597418520) (lf 12013838499) (lf 12013838499)) (node (lf 13758963909) (lf 13691732026) (lf 13758963909) (lf 13758963909)) (node (lf 15570862244) (lf 16845881406) (lf 15570862244) (lf 15570862244))) (node (node (lf 1695919) (lf 119856096296988) (lf 15570108504) (lf 1695919)) (node (lf 97318390292645) (lf 1117002666804314140) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989720716) (lf 116561655005256) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859763) (lf 8781532959386884407304) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 900825483422728199) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1117012565899018330) (lf 1482805) (lf 1482805)) (node (lf 120960574963860) (lf 14362329174) (lf 120960574963860) (lf 120960574963860)) (node (lf 3211529) (lf 90169885884436) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635348) (lf 1116976278524887064) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216705583) (lf 136351522422836) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034767) (lf 1130514567211335702) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260721) (lf 7010483408616565243930) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740205143286557491204) (lf 3391859) (lf 7453340380972290916390) (lf 9740205143286557491204)) (node (lf 1417381) (lf 119858310889500) (lf 1417381) (lf 1417381)) (node (lf 126458200178888) (lf 9150593969139103825978) (lf 126458200178888) (lf 126458200178888)) (node (lf 7047274569) (lf 138002265997386) (lf 7047274569) (lf 7047274569))) (node (node (lf 14026940557) (lf 119858311290970) (lf 1044946171204403274) (lf 14026940557)) (node (lf 3288719403) (lf 14362001436) (lf 3288719403) (lf 3288719403)) (node (lf 1827023) (lf 136352864600136) (lf 1827023) (lf 1827023)) (node (lf 16577781975) (lf 84671790792716) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1008916274136809479) (lf 1253401) (lf 1253401)) (node (lf 65424633159703) (lf 7084387492795500675124) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 15436071014) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 114359142055956) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 98966247473176) (lf 10805829783) (lf 10805829783)) (node (lf 864796144030826654) (lf 8265006136212335362102) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 1130493677161185312) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211583) (lf 114359544709146) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 93469226123296) (lf 548899)) (node (lf 53330676293657) (lf 8486367048604578218008) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 117659958689846) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1130496976098770982) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9887580933094851559428) (lf 9328361479) (lf 111062486171696) (lf 9887580933094851559428)) (node (lf 11879637157) (lf 1008906378532012060) (lf 11879637157) (lf 11879637157)) (node (lf 128106595131529) (lf 7896161332227578953792) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040902830) (lf 84671522357256) (lf 16040902830) (lf 16040902830))) (node (node (lf 14161240211) (lf 98965375664180) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 981884785868357686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322158224) (lf 1671294) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1810621) (lf 127552744914956) (lf 1810621) (lf 1810621))) (node (node (lf 87971199107220) (lf 117656200593419) (lf 87971199107220) (lf 87971199107220)) (node (lf 1414162721943142426) (lf 8043681235024925491252) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103972048137830297449857048) (lf 1130485979237498892) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3375389) (lf 7453205264187376533526) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 8781559994178788212768) (lf 2483101701)) (node (lf 1008911880453079192) (lf 1117004867975446552) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953868501719538221060) (lf 8486367067296275890234) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859779) (lf 138000118513706) (lf 1859779) (lf 1859779))) (node (node (lf 647199) (lf 11543863324) (lf 111063828348996) (lf 647199)) (node (lf 10994520702000933650442) (lf 954868679756480540) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301387) (lf 1035933475868033088) (lf 121510062301387) (lf 121510062301387)) (node (lf 974899) (lf 792708307113869320) (lf 974899) (lf 974899))) (node (node (lf 99516071190661) (lf 981886979388424203) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 1671340) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 1035944470984310868) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 7010456383720266088468) (lf 3219847) (lf 3219847))) (node (node (lf 120409073868947) (lf 1032203) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 9150539922645040398388) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 1130496974890811412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 7453340372176197894166) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 7453250308979743342630) (lf 13221666949)) (node (lf 15235080355) (lf 9150566928849641881624) (lf 15235080355) (lf 15235080355)) (node (lf 14295867589) (lf 8043735281518988918842) (lf 14295867589) (lf 14295867589)) (node (lf 15638257891) (lf 16846143582) (lf 15638257891) (lf 15638257891))) (node (node (lf 2214731789) (lf 229387) (lf 7453367415764194721854) (lf 2214731789)) (node (lf 95119232770189) (lf 126457528238108) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8265105225299742343240) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 936823495189987336) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615582834835) (lf 981890281211904064) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856916) (lf 16644407416) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 7453232284685629177876) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 954857689203769368) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 7379535399074901999670) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701903) (lf 1130534358420930582) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424565) (lf 7453223280784909303834) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187370117) (lf 3375481) (lf 8191264187117543702566) (lf 110511187370117)) (node (lf 99517413499013) (lf 864790088797028380) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 12483280954) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 1130525566220091472) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879587985) (lf 1409163) (lf 1044957166320730200) (lf 11879587985)) (node (lf 3154468903) (lf 1117012562409111580) (lf 3154468903) (lf 3154468903)) (node (lf 5436465225) (lf 1008922878454530132) (lf 5436465225) (lf 5436465225)) (node (lf 1693419988264484952) (lf 8559982881516640485388) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 18143619768329) (lf 109960491941960) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730988573316399126) (lf 8043618184630142189620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348761) (lf 1130485978969063432) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 7453340371076686266388) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 7084369463003828371480) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 864791192469504054) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926708973774) (lf 16845635616) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3350935) (lf 7231979445490303877146) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 104464342564896) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 918844285347495960) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6644392003) (lf 981884782781349942) (lf 6644392003) (lf 6644392003)) (node (lf 123709890896033) (lf 1130511269750145062) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552868493) (lf 819738704393715736) (lf 7453340386469849055280) (lf 112711552868493)) (node (lf 15637815463) (lf 864793387331960860) (lf 15637815463) (lf 15637815463)) (node (lf 50033081278531) (lf 9150539929242110165056) (lf 50033081278531) (lf 50033081278531)) (node (lf 909417) (lf 8559982879317617229832) (lf 909417) (lf 909417))) (node (node (lf 46732801122323) (lf 954863185889493046) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369129474381430800) (lf 12483657786) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107603027) (lf 117661971955796) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 7453367388276404027404) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 14630871130) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 9150485879449511854132) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1558297154224275530) (lf 1130494775330652172) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 91269531746326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 8781397866791225835556) (lf 4630618117)) (node (lf 2617548835) (lf 8265096191712208519192) (lf 2617548835) (lf 2617548835)) (node (lf 1459212463588810756) (lf 7822320309438543102010) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 15638225093) (lf 16845766704) (lf 15638225093) (lf 15638225093))) (node (node (lf 1302673) (lf 100064886702108) (lf 13556711498) (lf 1302673)) (node (lf 102816082665643) (lf 1035933474257109020) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301381) (lf 954875284611039304) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056439) (lf 9127526408) (lf 2056439) (lf 2056439))) (node (node (lf 810731505810817156) (lf 12482723851) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 14228488276) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 119861129461846) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293443) (lf 6051252713483388846100) (lf 3293443) (lf 3293443))) (node (node (lf 981886983751221386) (lf 810731499300290584) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356211759) (lf 8486484157588052852788) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 1130488178931875862) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 7674755344256643710998) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3514795) (lf 104464745218086) (lf 188423)) (node (lf 160531180961796) (lf 9150593950447406153752) (lf 160531180961796) (lf 160531180961796)) (node (lf 7822338331541218279556) (lf 954865384040333370) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911075) (lf 1130514569895690302) (lf 16040911075) (lf 16040911075))) (node (node (lf 3288473609) (lf 9329164316) (lf 8191264200311683235902) (lf 3288473609)) (node (lf 103915728511117) (lf 963886874261880860) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920488879407095882) (lf 8265123239698251857992) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 8523800679) (lf 7010429357724455305228) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171532435) (lf 12885426187) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366241173668) (lf 7379517383576880857140) (lf 103366241173668) (lf 103366241173668)) (node (lf 14967038163) (lf 136354072559706) (lf 14967038163) (lf 14967038163)) (node (lf 3260685) (lf 765693306419363860) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 6862999526919656341528) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372719) (lf 8043618185729653817398) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451359) (lf 1130496975293464602) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408183) (lf 93468823470106) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490135177) (lf 3473785) (lf 7453277332776530870314) (lf 13490135177)) (node (lf 1368103) (lf 981883680853491740) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 7896107289032050409536) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257865) (lf 1130534363252768862) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 837768496066019380) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1117015860944044060) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502259728) (lf 116561923784788) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754200477928) (lf 720652912099065868) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 48930482233365) (lf 1671307) (lf 48930482233365) (lf 48930482233365)) (node (lf 855784546461073558) (lf 9150422829054728552500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332425) (lf 1130494775062216712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 936830092259754004) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 7084387477402337886232) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 9150485880549023481910) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926440472734) (lf 137999447425056) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473729) (lf 909811793030365210) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 90170691190816) (lf 286725)) (node (lf 18143888220177) (lf 8043618169236979400728) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197630113) (lf 112162400878646) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 1130500274499485732) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 352267) (lf 3416479) (lf 7453340383171314171946) (lf 352267)) (node (lf 88859811120685952352403462) (lf 98964502642716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 900825487046672448) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 7453151213295266594824) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 981883684142137396) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 1032220) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 119860458668122) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056411) (lf 7453250294686092181516) (lf 2056411) (lf 2056411))) (node (node (lf 10330573015638421438472) (lf 14227767303) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9076653868811560468630) (lf 8043645206227906461748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 1130514566271811592) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490073) (lf 84672461881366) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3391829) (lf 7453340377673756033056) (lf 1335443)) (node (lf 123708011454623) (lf 9150485864056349065240) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663171) (lf 136351656640566) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 1130531060959739942) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 918828891648401546) (lf 981868290979348504) (lf 936845485422542896) (lf 918828891648401546)) (node (lf 15637815433) (lf 1008908577555300380) (lf 15637815433) (lf 15637815433)) (node (lf 120410416455883) (lf 119859653066816) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449747505) (lf 91268592222216) (lf 7449747505) (lf 7449747505))) (node (node (lf 46732801187861) (lf 12214951990) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 1116998272247857216) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 119860995244116) (lf 14430150867) (lf 14430150867)) (node (lf 17249018081) (lf 1044912086343942156) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 15033524320) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 1117004869854494772) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350171) (lf 1130514566540247052) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326241) (lf 7453277321781414592534) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 855774095059959844) (lf 10000343173)) (node (lf 6644129827) (lf 8265105198911463276568) (lf 6644129827) (lf 6644129827)) (node (lf 13758931139) (lf 954875283671515194) (lf 13758931139) (lf 13758931139)) (node (lf 15571108004) (lf 1130525564072607792) (lf 15571108004) (lf 15571108004))) (node (node (lf 1695883) (lf 116557561364508) (lf 122059750096976) (lf 1695883)) (node (lf 837765199746654346) (lf 954873077803057180) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 936861435992506508) (lf 7896161336625625464904) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056403) (lf 855758701897170952) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 102263037575175) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1008926174841929818) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 126458199326806) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 7674566191972782178324) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 1008889885857382424) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148527) (lf 9150593965840568942644) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 1130500273559961622) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 1044917583902081046) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9739988966106397196292) (lf 3457393) (lf 122056931524646) (lf 9739988966106397196292)) (node (lf 11611185315) (lf 10201579544) (lf 11611185315) (lf 11611185315)) (node (lf 117661570236610) (lf 9150566947541339553850) (lf 117661570236610) (lf 117661570236610)) (node (lf 9076870068535266394278) (lf 1130534361105285182) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731940489) (lf 105564659515403) (lf 936859779073704010) (lf 9731940489)) (node (lf 846771849111306380) (lf 1117009263874179100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695947) (lf 1008916276150272072) (lf 1695947) (lf 1695947)) (node (lf 16712130791) (lf 675616915825278988) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870386017198226) (lf 105562445430848) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 15033417824) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 104463537258516) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 8043591147639215128600) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327662) (lf 918839889314185270) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 105785658228184424395685918) (lf 1130517866014703642) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440955) (lf 792718202718519322) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3424585) (lf 7453232291282698944544) (lf 155659)) (node (lf 53328528777233) (lf 918839887300919320) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595480224) (lf 9150539923744552026166) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457250336) (lf 1130517866685792292) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1400971) (lf 3441023) (lf 999892582073565226) (lf 1400971)) (node (lf 127005875298467) (lf 112162400288796) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399305) (lf 1035940077366984768) (lf 14027399305) (lf 14027399305)) (node (lf 8523735087) (lf 82472499068936) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 12080734260) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 981883686356729908) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 15436709990) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056381) (lf 104463000387596) (lf 2056381) (lf 2056381))) (node (node (lf 88520954912905) (lf 1008923970718318603) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629418) (lf 9150449850652492824628) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426767385) (lf 1130531058946473992) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244315) (lf 8191048005539336503318) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3359063) (lf 909815091565248544) (lf 1089541)) (node (lf 123708011454609) (lf 1008918476918358040) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 918839889582620730) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 1130507971483648042) (lf 6913024067) (lf 6913024067))) (node (node (lf 253969) (lf 83571339624459) (lf 114361960628286) (lf 253969)) (node (lf 127555161342088) (lf 102263037575196) (lf 127555161342088) (lf 127555161342088)) (node (lf 981897982156300426) (lf 123158187999296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7047094321) (lf 7453250292487068925960) (lf 7047094321) (lf 7047094321))) (node (node (lf 99516071190675) (lf 864793392365174842) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 1117002670294368328) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 9150593983432754987092) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 82473304375316) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 15436177510) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 8265096207105371308084) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 1130488178797658132) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 10067050518) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 936838888352776228) (lf 11074117765)) (node (lf 15235063971) (lf 8265123213309972791320) (lf 15235063971) (lf 15235063971)) (node (lf 14295834821) (lf 1117004870257147962) (lf 14295834821) (lf 14295834821)) (node (lf 1892455) (lf 16845979722) (lf 1892455) (lf 1892455))) (node (node (lf 927837191354318986) (lf 123151744991239) (lf 15972810840) (lf 927837191354318986)) (node (lf 103915728511147) (lf 109959619084316) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 9150539933640156676168) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7674755336560062316552) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546404981246148614) (lf 112163072073792) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 15033794656) (lf 29140480991253) (lf 29140480991253)) (node (lf 117112082825364) (lf 1117010363788755030) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227913) (lf 738671708655091732) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635340) (lf 83571339657240) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823216672815) (lf 12080627764) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 1130517865746268182) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 7453205266386399789082) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205143287027277830) (lf 3424627) (lf 8781532975879558823974) (lf 9740205143287027277830)) (node (lf 12148056197) (lf 1409052) (lf 12148056197) (lf 12148056197)) (node (lf 126458200178882) (lf 1008908579568877626) (lf 126458200178882) (lf 126458200178882)) (node (lf 66527500755017) (lf 1130525565817438282) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715081) (lf 123156845821963) (lf 1071967769371279434) (lf 10805715081)) (node (lf 3288719399) (lf 1117010363385823260) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 13422805064) (lf 1958095) (lf 1958095)) (node (lf 16577781943) (lf 7010456379322219577356) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 1008916277022687304) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 7379535397975390371892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 1117019159881777254) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178773) (lf 9932832788) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 9150395792063801491480) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 8486367065097252634678) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162911) (lf 1130494776672829472) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 10335485978) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 7453250305681208459296) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 105563317338136) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 8265123229802647207990) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 1130500274633703462) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9887580933094851559428) (lf 105562444922887) (lf 11811881008) (lf 9887580933094851559428)) (node (lf 11208532105) (lf 12214255644) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035209) (lf 8043735284817523802176) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040706222) (lf 7010456377123196321800) (lf 16040706222) (lf 16040706222))) (node (node (lf 7748434236364146507923) (lf 864791193341919286) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 12215222326) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 136353133084792) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140754267373756) (lf 130851279847436) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 84122707067016) (lf 1008926169741606923) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015911276699) (lf 8265042163909842763828) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 720658409657204758) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 8781587015776552484896) (lf 4630585349)) (node (lf 1008911880453079184) (lf 112160387612696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1459205866317692932) (lf 105565599039546) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1859747) (lf 1130525563669954602) (lf 1859747) (lf 1859747))) (node (node (lf 647215) (lf 98965375057948) (lf 127556503011396) (lf 647215)) (node (lf 1342097980609806346) (lf 963875879145439260) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724082829) (lf 136352327729216) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 8781442887394336833544) (lf 811059) (lf 811059))) (node (node (lf 117108257235077) (lf 981886982677020730) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959873587) (lf 136353133461624) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 136353669906516) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 7453178241490100633620) (lf 3227907) (lf 3227907))) (node (node (lf 837756402512576650) (lf 1138814) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244535) (lf 954862085505450036) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029609626) (lf 1130507970007253012) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 855766398478565398) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 96768163708966) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 981868290106933272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 8265096210403906191418) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 16846225512) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473613) (lf 1138716) (lf 882809986475393086) (lf 3288473613)) (node (lf 103915460059277) (lf 1671196) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 117661166649416) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 1044909887320686600) (lf 8121147495) (lf 8121147495))) (node (node (lf 118207768879251) (lf 1008911876090232839) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387137825643986964) (lf 1409150) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 1008926171754922074) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 747678907909849108) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 981879286968041496) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 918836590779252790) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909938767) (lf 1130491477735243802) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506485) (lf 91269800181786) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490004101) (lf 3408249) (lf 8781559997477323096102) (lf 13490004101)) (node (lf 12148121765) (lf 900818886352863260) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 1116994970625966138) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 1130534362313244752) (lf 1908967) (lf 1908967))) (node (node (lf 14027071633) (lf 136350985707640) (lf 1071978764487606360) (lf 14027071633)) (node (lf 4228243499) (lf 119855223881756) (lf 4228243499) (lf 4228243499)) (node (lf 6510223439) (lf 1035944476218802260) (lf 6510223439) (lf 6510223439)) (node (lf 206716307161192) (lf 87970325725196) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48930482233367) (lf 119860458774618) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841239) (lf 8264979113515059462196) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882121) (lf 1130488177992351752) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326229) (lf 855765298966937620) (lf 3326229) (lf 3326229))) (node (node (lf 14966579355) (lf 7379517368183718068248) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 7822320307239519846454) (lf 175926223028272) (lf 175926223028272)) (node (lf 8265145767599913156766) (lf 1130507970812559392) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375425) (lf 7453340374375221149722) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 111061412429856) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 7822320290746845429784) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 1130514568285077542) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112711552835717) (lf 837753102903230488) (lf 855780692129726512) (lf 112711552835717)) (node (lf 15637733513) (lf 900822184887795740) (lf 15637733513) (lf 15637733513)) (node (lf 12175256455500754599946) (lf 954868682575216704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 909393) (lf 87970057289736) (lf 909393) (lf 909393))) (node (node (lf 29139004497941) (lf 981884783653765174) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702701) (lf 1116994973712973882) (lf 11879702701) (lf 11879702701)) (node (lf 5704933443) (lf 9150548947436481200212) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563640414) (lf 7674755338759085572108) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 32437673631771) (lf 1117012563684425818) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029098) (lf 900818889976905780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558297154224275482) (lf 1130496974353940492) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178785) (lf 7453232285785140805654) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 792723700276658212) (lf 2483200005)) (node (lf 2885984291) (lf 8486457120597125791768) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342723) (lf 8265042167208377647162) (lf 112713432342723) (lf 112713432342723)) (node (lf 15638225061) (lf 1130507971886301232) (lf 15638225061) (lf 15638225061))) (node (node (lf 1433745) (lf 102258473926663) (lf 122059347443786) (lf 1433745)) (node (lf 102815948431523) (lf 12885426204) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 1008918480139583560) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 122054918258696) (lf 2023651) (lf 2023651))) (node (node (lf 954846693886673028) (lf 12483387450) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148170899) (lf 1117009267364134996) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 9150566962934502342742) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3318163) (lf 6125039689778361270292) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 837753097467166744) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211743) (lf 119858847760436) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853205) (lf 1130491477466808342) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 909809594007109654) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3539297) (lf 107763280150566) (lf 319495)) (node (lf 160532187619332) (lf 1008889887871205400) (lf 160532187619332) (lf 160532187619332)) (node (lf 14430052547) (lf 8043744288718243676218) (lf 14430052547) (lf 14430052547)) (node (lf 15504007335) (lf 1130517868430622782) (lf 15504007335) (lf 15504007335))) (node (node (lf 5435957257) (lf 98967589650443) (lf 8781560010671462629438) (lf 5435957257)) (node (lf 103915460010125) (lf 981901273039798300) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 981894678385999944) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 7453151215494289850380) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 12886040640) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241173652) (lf 918834391621746740) (lf 103366241173652) (lf 103366241173652)) (node (lf 14430134423) (lf 14630764634) (lf 14430134423) (lf 14430134423)) (node (lf 3293453) (lf 8560054943508725055508) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 7084360455804573614104) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 8486340043499488362550) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364418639) (lf 1130500273828397082) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424567) (lf 7010528444612839030810) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900803498022609028) (lf 3506553) (lf 792726998811541546) (lf 900803498022609028)) (node (lf 10846928735012479320070) (lf 1008905279020367900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 8043681241621995257920) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016073) (lf 7453115184498247565320) (lf 16712016073) (lf 16712016073))) (node (node (lf 1543675923) (lf 864790088797028363) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 123153758814236) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 14362968150) (lf 114912858317001) (lf 114912858317001)) (node (lf 140754200477928) (lf 738667310608580620) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 48929945329673) (lf 136353133191288) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989974220161190) (lf 837768495193604148) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 8560226080294565445652) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104918) (lf 7379535382582227583000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421873) (lf 954875283403079734) (lf 106115691421873) (lf 106115691421873)) (node (lf 1004422578034032798) (lf 1130525562998865952) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506497) (lf 936833390794637338) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 7453223284083444187168) (lf 548869)) (node (lf 35736342732825) (lf 102264782405656) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194305052832) (lf 8043735279319965663286) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 53332287299617) (lf 16845668388) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 614411) (lf 3359103) (lf 855777393594843178) (lf 614411)) (node (lf 12282290339) (lf 837769590141796380) (lf 12282290339) (lf 12282290339)) (node (lf 15638012101) (lf 954875284074168384) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 666607517547266056) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 1008905281906409524) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 136347898544156) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 15034056800) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056379) (lf 765688908372852748) (lf 2056379) (lf 2056379))) (node (node (lf 88520954929301) (lf 14227767307) (lf 88520954929301) (lf 88520954929301)) (node (lf 1531963) (lf 8265006135112823734324) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 1130517864806744072) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522841) (lf 7010456384819777716246) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3424597) (lf 855771896036704288) (lf 1597587)) (node (lf 106113677861009) (lf 900803496814116888) (lf 106113677861009) (lf 106113677861009)) (node (lf 1728707) (lf 12214845494) (lf 1728707) (lf 1728707)) (node (lf 1153045214564843680) (lf 1130534359494672422) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 918828891447050372) (lf 1008889888743620632) (lf 999895880608448560) (lf 918828891447050372)) (node (lf 96768164659336) (lf 1035930175722176540) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410282221763) (lf 9150566950839874437184) (lf 120410282221763) (lf 120410282221763)) (node (lf 860241) (lf 7453232278088559411208) (lf 860241) (lf 860241))) (node (node (lf 46732801122309) (lf 1116992772475125814) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 105564660023360) (lf 12953460881) (lf 12953460881)) (node (lf 14698586323) (lf 9150566961834990714964) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 1071933684510818316) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738707987) (lf 1117015862219309152) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 112162266660916) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 1130517865075179532) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178789) (lf 792716003695263766) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 7453367401470543560740) (lf 11074084997)) (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (node (lf 14295802051) (lf 981896881435787322) (lf 14295802051) (lf 14295802051)) (node (lf 127558517031076) (lf 1130531061630828592) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1433759) (lf 119852807454727) (lf 130855843250256) (lf 1433759)) (node (lf 837764100167843978) (lf 1008916274136809500) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 990906280989769868) (lf 8043735289215570313288) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056371) (lf 8781505937789120135176) (lf 2056371) (lf 2056371))) (node (node (lf 47832447000599) (lf 102263037575179) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 1035947772606201946) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 1035945570495938646) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 720657310145576980) (lf 3383707) (lf 3383707))) (node (node (lf 10477894764999764770828) (lf 1035911484024258584) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638576148511) (lf 1008905281033994292) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 1071939182068957206) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 127554489745446) (lf 79791760533807327459983364)) (node (lf 12148056227) (lf 98967589650460) (lf 12148056227) (lf 12148056227)) (node (lf 126457663258818) (lf 981886981804605498) (lf 126457663258818) (lf 126457663258818)) (node (lf 1908841) (lf 1130534361507938372) (lf 1908841) (lf 1908841))) (node (node (lf 10805715085) (lf 109962706092043) (lf 8560226109981379395658) (lf 10805715085)) (node (lf 846773498580074636) (lf 116556688949276) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972619) (lf 126457259802696) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 6125012663782550487052) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386419859607) (lf 112163608944712) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 30239992635415) (lf 9150404814656219037748) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 1117015861346893920) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 107762072190996) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 8264952076524132401176) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299327646) (lf 7822284278442500816950) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 105785658223678075989245982) (lf 1130525562596212762) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506491) (lf 104463939911706) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 7674593220167616217120) (lf 286739)) (node (lf 53330676293661) (lf 7822284261949826400280) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231053472) (lf 954863185017077814) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1585320401054597152) (lf 1130525563267301412) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1663115) (lf 3506559) (lf 1044928579018358826) (lf 1663115)) (node (lf 127005875364007) (lf 954863182198259740) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012041) (lf 13691781184) (lf 15638012041) (lf 15638012041)) (node (lf 69826438291503) (lf 7453160220494521352200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 1116991671687872519) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 12081004596) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 126457528434790) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105565) (lf 111060070252556) (lf 2105565) (lf 2105565))) (node (node (lf 720660063086346376) (lf 14362001419) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414164371814629402) (lf 864790092957876276) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103971162662587912732344344) (lf 1130534357481406472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277083) (lf 8559982887014198624278) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3424599) (lf 8191264183819008819232) (lf 872488965)) (node (lf 864779649745617040) (lf 1035940074682630168) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1613893) (lf 7822284280641524072506) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 1130514568553513002) (lf 6913024035) (lf 6913024035))) (node (node (lf 385041) (lf 83572212875288) (lf 12751405118) (lf 385041)) (node (lf 127555161325704) (lf 900825483422728220) (lf 127555161325704) (lf 127555161325704)) (node (lf 981897982089117834) (lf 1008911878103760960) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657385142991847472) (lf 7010555456314998652936) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 117108257235091) (lf 900822189384204346) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 109962706534472) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 1008922873220038740) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 675621313871790100) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 16643981323) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058221) (lf 8486457135990288580660) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1130491477332590612) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 122055857782806) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 999889283538681892) (lf 13221601413)) (node (lf 11476983971) (lf 8486484142194890063896) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 112162669314106) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 16846028880) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 123154631229468) (lf 130856782774366) (lf 1187857)) (node (lf 97318390292621) (lf 116561923440668) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 954873080621727816) (lf 5436465227) (lf 5436465227)) (node (lf 1126035161941164210) (lf 8191264170624869285896) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 84023517546408279848181766) (lf 954868683447631936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1387137825643986964) (lf 15436447846) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990909030104334484) (lf 8486511200076538052698) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260681) (lf 8560027921910960783380) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 810742501127651352) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96111964126363120197550110) (lf 1116991672091082804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034719) (lf 137998776336406) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375413) (lf 720660608680460314) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9731907717) (lf 3539315) (lf 7674755353052736733222) (lf 9731907717)) (node (lf 1482917) (lf 819754091852234780) (lf 1482917) (lf 1482917)) (node (lf 1646665) (lf 126456320278586) (lf 1646665) (lf 1646665)) (node (lf 8121032777) (lf 1130534361910591562) (lf 8121032777) (lf 8121032777))) (node (node (lf 11879456905) (lf 123156846174304) (lf 1071971067906162768) (lf 11879456905)) (node (lf 4228259887) (lf 1008926169741606940) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1117002667207360584) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 7453178237092054122508) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 13422362635) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 918836590645035060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 16644030584) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195157) (lf 127553281785876) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 810731504266543128) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 1130496975696117792) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277119) (lf 127553684439066) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 765699903489130528) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 9150449835259330035736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6644342851) (lf 119858981978166) (lf 6644342851) (lf 6644342851)) (node (lf 123710025113761) (lf 16845684774) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1206973497100812292) (lf 83572212072472) (lf 127555160834096) (lf 1206973497100812292)) (node (lf 15637733541) (lf 1116992771199516700) (lf 15637733541) (lf 15637733541)) (node (lf 1044949476249731208) (lf 8265096213702441074752) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407076245678) (lf 7453178234893030866952) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 900819990360948790) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 864793394579767354) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 8043744303011894837332) (lf 1728595) (lf 1728595)) (node (lf 69826975227999) (lf 7453340366678639755276) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 87971199107208) (lf 1008926172627337306) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015911211163) (lf 8486403092794760036404) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 1130491476795719692) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440925) (lf 7453223278585886048278) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3227993) (lf 1071944679627096096) (lf 1409392645)) (node (lf 1008911880453030032) (lf 7896161310237346398232) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 11953868501719538221060) (lf 9150449853951027707962) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007363) (lf 1130531061228175402) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 100059182235655) (lf 130855037943876) (lf 81605370723245044590002182)) (node (lf 1342104577880973322) (lf 981890277923356700) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 112713566560397) (lf 12885934144) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 104462731952136) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 1008908580441292858) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 13691617406) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 14228111444) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 693635712381304852) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 136348771008632) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738356244511) (lf 117659824472116) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224362949183415074970) (lf 1130517865612050452) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 8191210135125922136086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7453277330577507614758) (lf 7231862348606289805445)) (node (lf 1351717) (lf 8486511163792654336024) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 116560715481146) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 16846274670) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957261) (lf 136348770959388) (lf 7674755366246876266558) (lf 5435957261)) (node (lf 103915728511141) (lf 136353133035548) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 9150548940839411433544) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 5534689831825006821388) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171548823) (lf 1008911876090232843) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347742228) (lf 6863008549512073887796) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856315822162) (lf 126458467762266) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3195149) (lf 93468420816916) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 11543969816) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 7822257256844736544822) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 1130493676758532122) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 7453232287984164061210) (lf 3522869) (lf 3522869)))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 936839987864404006) (lf 110511187435657)) (node (lf 11611185285) (lf 112162266054684) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 918844288031850560) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 138003608223832) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14027202705) (lf 11543756811) (lf 1071984262045827160) (lf 14027202705)) (node (lf 7449468971) (lf 1035951066443415580) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 14228750420) (lf 6510223433) (lf 6510223433)) (node (lf 206716307161176) (lf 7010483400919983849484) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346057) (lf 123158993305611) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 8486340042399976734772) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 1130491476527284232) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162391) (lf 8560145015501272629268) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 100065759117336) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 8265042165009354391606) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708973726) (lf 1130514567882424352) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3408193) (lf 855768597501820954) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3260753) (lf 10738139168) (lf 1204363)) (node (lf 87046201075363972785569808) (lf 7896107267041817853976) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13624713411) (lf 9150593966940080570422) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 1130517866820010022) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 774698310208405636) (lf 864774695634010119) (lf 882802289893998640) (lf 774698310208405636)) (node (lf 11879620745) (lf 112162668757020) (lf 11879620745) (lf 11879620745)) (node (lf 1486230763019452426) (lf 117660629778496) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 909361) (lf 7453205256490795139080) (lf 909361) (lf 909361))) (node (node (lf 46731190542357) (lf 1008906378532012043) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 112163072344128) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 963886876946251860) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640382) (lf 8191264172823892541452) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50029859676187) (lf 119855223881739) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150620029082) (lf 981896881033134132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1558297154224209946) (lf 1130500272888872972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211553) (lf 7453250300183650320406) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 111061680865316) (lf 4630683653)) (node (lf 6644080675) (lf 116558433779736) (lf 6644080675) (lf 6644080675)) (node (lf 117111478853827) (lf 109963645616186) (lf 117111478853827) (lf 117111478853827)) (node (lf 15235326117) (lf 1130514568956166192) (lf 15235326117) (lf 15235326117))) (node (node (lf 1695889) (lf 102263909990428) (lf 127556905664586) (lf 1695889)) (node (lf 102816082649251) (lf 1116998268757737500) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301325) (lf 1035940077903855688) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 127552476479496) (lf 2023635) (lf 2023635))) (node (node (lf 954862087250813074) (lf 1116994970222804999) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12550856883) (lf 116559776301140) (lf 12550856883) (lf 12550856883)) (node (lf 12544182333624451366932) (lf 981902374967394390) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3449251) (lf 87970862596116) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 864774695634042904) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 9150566944242804670516) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1130493676490096662) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 8191264178321450680342) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3424615) (lf 111061815083046) (lf 1122313)) (node (lf 11611185315) (lf 126454038577176) (lf 11611185315) (lf 11611185315)) (node (lf 15503794371) (lf 963872583295090746) (lf 15503794371) (lf 15503794371)) (node (lf 16577847527) (lf 138001460691006) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288604689) (lf 100067101294603) (lf 936853182003937342) (lf 3288604689)) (node (lf 846773498580123812) (lf 1008922871206674460) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712335) (lf 8486511190180933402696) (lf 1712335) (lf 1712335)) (node (lf 8523800631) (lf 666609716570521612) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782210711) (lf 1116998268757737479) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517749035156) (lf 7822239241346715402292) (lf 99517749035156) (lf 99517749035156)) (node (lf 16577716439) (lf 1117012562812010586) (lf 16577716439) (lf 16577716439)) (node (lf 3326221) (lf 96766955749396) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 7379508360984463310872) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 102266795671606) (lf 105015911309487) (lf 105015911309487)) (node (lf 105784551419033653416149022) (lf 16845586458) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 7453250302382673575962) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3539321) (lf 111062083518506) (lf 1138699)) (node (lf 10847144907794593103878) (lf 1035926877187244060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 8265042170506912530496) (lf 57729796874249) (lf 57729796874249)) (node (lf 2040041) (lf 5682263782215928414216) (lf 2040041) (lf 2040041))) (node (node (lf 1812111379) (lf 864790093830291508) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 15435874332) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 1035947774753685594) (lf 123709085573325) (lf 123709085573325)) (node (lf 17181909238) (lf 91268860657676) (lf 17181909238) (lf 17181909238))) (node (node (lf 48930482233353) (lf 13691347070) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220161174) (lf 7379562419573154644020) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287332377) (lf 1130500272620437512) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293463) (lf 999880487445659668) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 918836588765986840) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 981896881167351862) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 1130534359092019232) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 999883785980543002) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p38531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c72a81ed07d20fb41bb8e3b1b420fbc382800b099a134c26c88f3019a03d411685f91ce53956186870d0e121c1c20883e507d20d941bb81fb03e638ec0428dc70d46475c14e8e548017021406a800aa4871cbc90b91ed1c551f3608087cca48301940018148a44f220c3e35225811e1374066472fa44e0c3404492251cae1c3438487070e5e074c0fd81f703e607b420883e506ca0a546e38e3b247e475a3e6c7cd016d48ee438877aa45f1dec916c8710ec9475e6c0805b05e2036c6f98ddf245a05cc08087cd8ece455c0a4472f861a475c9138089244a395c38687090e0e0fa41f680cd07de10441bb91e90e5d1cf639e87cc8e5f1c14397923b1b1a447c91781dd0d4a3732917c6a51bc936366c68de703ca36ea6c6c1dd03c23742397ce3b247e133400580db052a0a5c3518d8c80170bc418d91e30f8a002c02d872f245e370a91fc083010a376a913c30d0112489472b8707244e0fa41f683ef06ee475c06691e91c56371c71d8ddf05ee077404184cd00b6478c071923d89be393a91dcddd03ba371291cc08923b948de4408776a44f381c9138e3aa40b016c902523580b600cc06c8173246701948f0c0b723c21d22913ce57061a02249128e2b047a07b40f981f703f6074c064870d05be489a918c31b0f8a1cbc917c7b9056948b66e38e5300b6136405b522781121c143528dc71c9e016c91391f31c9948ae3518e36a453218c3c7522785ee021438284d716920ad43dd87330ec602dc06f8dd50b3237f28ebc70d0e121c1c05d80e723ad4896383824f0591488e11e8085097a12d47338e6f0082105400a522187de0d941f251eb8e0a477c8f18e7523b647aa90fc1dd029148761868380a2cb0c6c8b2827ca43722043d7521991061e2a90bc70d0e0e0b8c173808d0612484a90ac2e72427092416452118f16483e4418762a41b07b4383830324170ffc1f452098f3a086239bc10100b61cda903d1e10f3936e66dc81c1011236aa902c101016e1cde3b087630eca1cbc39987370f3a1e2c3bd8219035617240a55203809a027a900c10302c147fe13e91fd8efa218c3da51fb829201943bb88810e9147e63cf91f791061dba8fac48d00f947b6383808d23d947ce25a84aca29b023c8a651f18e7a1eda8f7c7b7016e1cf43b441bd8e0e1c140de51ed86120b128f5d11f1cf547a6383870523cf022c0dc51e5848209f20dec10b0379478e18d80b70f8a47864408760a3bf1c14071831b0f8a1cbc3b080b7099e47626dcc1bf038236e46d591dd8096027a8edc70509aa47668b58e6e90cb02ec05e83ec8e831d0443251d788220fa28eac6d30e3e442688486f2a3a7022c0de510b89d617f21f3c6d322150f961f380c707c945e62c384f70cde45e28e8c4490fbf17142a447458e8a1f7a8c9d1930fc1094612882530d9d473e33b86fa869f045c12b834ea39b14f48e5c8290dee1d0e3a1887ca36b46d444351c98412182a8e3c38f0d6e16728e2c1590701470e36a866d0de547060d181caa37f20a419787430faa0d4a8dec6d30e4146ee1a991b990ea1f4644287d0a36f21d437b51b58e8e21cc37b51b3862a0fd28d8c5190a7946be3708556a35b0cdc1ae51ab8dd2463a8d4c6b706a5469e36986f6a34b093401551a3904e14f28d0c51b0b39467e36f8720a33b084c1fb519b87ee0dbc3fa87d991121f628ccc33906b9465e10783f68fa7147c2ce473f8fa60fdc39f87f8a32b221c8c9c8890f9d46461968352a31f1c9c37f486d90da1ae28c6c797104f21e4413518b907a22243c9518981ea10423c2c7430f09461e421885b0fcd46164119183911220f28c0c73f0fba0dba416c889105945fe3cb917d90f21f4a8bdc3070585148e28d85230866005440188810e5945e637991778c12145643b887910ad142e28580bf0a2945d636f83bf06d945ce28c853aa2e30064013845aa2df1c3c38985c1046608c40f68408a2db1094897516b811e139421284aea2d30eac1ad5167830e040c09d47038e4a1c0a8b2c7af11021f121d1c70707520e8a8b1c7070745458627581f90ac217d28afc3ad0e29457605f80c90461456e23386eb08c94566076818d00f9455e431877c8caf119c32986570d9d45561d3833906b5454e062802a849b092c12686cea2a31bac2728466a29f1394232514d89ce12ba8a5c0ed03d6062c117514989de03328a3c5c3098d451635e86c90ac9450e0f785f4a2831c9c381513f8dca1c0289ec0ed03d6062c11848479102211a89dc1872273040c09e42378b86132a119c237017608ca592cb25075230da89bc617226b138428951338e0e31ca131c12d04c600aa898c3050d2d44be04784e5095144b6384870b0c5144ae30e861b0e29185630a86110e2944a62708513017617e2893cd850b32362a892c26f0c95448e2b286eb22414466047841f2231448626f84850bef107423345f38bee03242f9427989be09e288fc1ef0c2e13842fc511d89be1234233511b81e2124403e511989621374254511789be12342324279891a144a133c27904ce00aa160c24f0581445636291138b861c52888c6cd0d7e0a2c1c0510f8bb2168c26b871ca21b140428480cca2171bd438f910990e6441e4448886a20b1b5c2bc86f6a207044c0db51018db21bda87fc5290a5600aa87ec335076a0e3287dc24f060e0a4287cc4f71a11) (ReplayFast.packedGroup 6 0x37741408dd705964cc46ed428182e6036498c81d30192031c02c823b23f61d4417d884f1bd21edc140532f83a64ce4997817301b20164976877711021d249998d9f005e019299cc17301b20bb48fd533380b205cc0e992ed0efa218c3da877711021d2406c80c9018e4ccc8fd806505f60014019933505030a043268698a66f070404953359c720b2c708533382e6074c06c933185e647ea997c05902e6074c99792ed0eee22043a4877d10c61ed40b980d903a60324063805923f6019417682f305f60014019921305024c0432686991c714cbe0b980d92632074c06391fb05da0bcc6ee93011bb548ce02c9232a65b0bd41758e3ca657032406384d71cf64ca633086989b5f1c146d7532785fa38e2992c705248345ac72d5235a46a380a90bc0c701821c1c8f2827d242e37ba8fdc0590ea2213c3db827d001e00148fd475180b21d443bf9240a45b13648ed4283a45a0a0a991c6951bfd4c86382870718360ee45ed531fa2d637da98ec0b707a24c6e3b387ef90c61fba6f5cdef059637aa903c0b7240e087298cc19b03714c5e34a8dd2a62b4c046c953138e0a13548b58dcaa623135405b530f9c7a0da46e2530d82020774042838906d206a4976930ba4761e32984d2bd1869483e00a80b7241e1cc2983c84f0f814c160fb837ca4271c1c7028e29011a484a981d3031bd10b2e12482caa6070e2471c480790e2201a980c0890e0e0b3c16252ff899a4a0471392fd860a1a52925d24b016d4bee3b180b6a4230e2405b921103514be671483891c794bde04692d0a5eb4b4c1fd4da18382480c6d042cb8e0e023416582c6a5e74a1410b4dcf9bf6373a978c05901a2024c03392efa5061d62976c10102914bae1c482b2a5d3147c2e4859ca5cf0c0c1f452e5810a0aca971c3b907e94b4638392d0a5c3222c3f1c8850fc54b7e02c80d903ae085c0a4923b0f414b7643187bea5b720843f9875ea5b3024c96bc7c1109e1d72901c08901d20b6490152d5845618a2969c8770ff14b46127830705914b3e96689eb1762047c54052cda59a04740908ae2a59b28fc09289c8a597213c39d4dfb9bf636f40bf8d729bf705dc0ba8d769b9f373c6fd81731b114b263868709030e102a8e6c51b0b0a47323a1c74310514b1e28a860aa58b1b4c37a52c3911620fe442883e90ef21e443b52a58ed202da418c83110b6223a412c88510494776197835283734a948ee8ddf0372392a955c6951cc906f61648e2c837306f4955870d0e0a1c2438392c3258a06e495c52c58d8e1aec1bf52c38d8e1aec95fc37f257b0fbc38392c1257a44ca95cc707258230d2955c70d011a022417188f2a533017438391e504fa485c6ed51dda54a477494c8ddca54b1b1c35d870725724a9c95f8ddf037a4aac0f983e907020c8c1458693254a2d3a95fd2b9254e1b1c36186bb0e0e2d5419183e507d207dc9618380a5734ae436386c30d764afc6f092c706464b1496052c7a57e378495c86c70d861aec5aa83c9162a4b161be92c385260a6c32252c1a5820ed41e48cb6a583309c1dc8beea57f06f495c86c70d760dfc95f832316aa4b0458a52bf8d8e1aec1bf92b9257e2fbc65b92c18792392a95fc6c70d760dfc95c8e4b07720ed461352b98d8e1aec383913316360c8c18e8c35257e377c0de837f25714afe38383e903e6377a95ec3bf17bd4aee8dc8350a5732f7c1df8e4aa56f0ae43de88710f6647cc95ac64d0d214ace0fb8380a3bb477471d52b18dba174439052af865e0d42956ce5b09ae3992955c707254e4aa60f983ec837310340f481b8837b07c40de52a786220c0c92f52a58d0e395a8eec1f3037a1b1c35d8707062a497c18883ed23ba0e02951c33507920e3a950c0e724714a7e188929d89c61a52443c889110e46f23b7c76f11061d2a893d1271ae94a6e2778694a5330c5492f929786224a562768694a527138c066529185d60bb470951dd85161a4a6d7c4d524fd36b607292489b2b02ec06091dc9b2336bc6d68d91037e36526d6c1c5038236b26d7cdaf1baa070c6cb528f81921a5293cc32f24f149b69368dbb03aa36f2946c2b5016e483c3dd47b991021ee2945c70522d638ba944c02f01294a1e43887b2a50b1e84941c8710e99499602e9264a5031c1426b927fa2d6387293ec05b016e48bc0a8527b81c602da93cc35123260e3a3f0c8890fc149de12091d6a4eb1c148b5527381be036c6bb52718d0e32da937d1b90de949b60eb81dd1ba949ae2aa8d3aa4d31a947275159808a4562933cc270d0e3082932c03100c946ee8dd86f4a4c71c1c36386bb03da0e041f6526191061d5a92fce5724bb1a7c71d47478e8e221c390525b9b1a39ca92ccd8d1b51495e00984a28e67021402e8732a4ab1ec4929c8830f7548b691687b2a4a301748f9524f811203ac04f473384821ccc8f9524d83aa070405b809524971d844408754a4930224021809ea48f1c1c63751ed89ba47b2922c765016d1ebe3d791f2a4871a9470f521784720b228f9c24104fd36362758d8ca3db022438291f2a3d31a1c6ae51d784fa1cce3d887330f760ad272ac70509ae37968b58e3e837b022c0de4d8d8e0a1cbe2b085fc8017395c383830d0016074c1f483ed06ee38ec384870d0822074c382872f223e47a46c6472f83a61a946e681dd23d23792005ce5724861cbc90b91ed061a)) (q (ReplayFast.packedGroup 6 0x1aec362864d0aca11b25ecd1ef04fd106614080c9018e4c5c1408dc105e60d9c6e8931317d24c646dd808303a6031c02c870524ea372c2cc8d5d0e3637249318dbd01b24a321b3c28103f207ec6e486c70d760e1495e828103f237045f493191b76020c0fd8dc905f207bc6de80d90d8e1aec1c281d30192031c02c8705083209fc3268bd90d3237146e9916b1b96135c05b87610ec6220444187550f760d9c9758dc297b337243868709062a2f625f4c0c701821c1c11c82410592370a20cc28103f207ec6e481ef0d8e1aec1c2870d0e1210645ecc40d257110660fc8281263236ec0418dc103f6372417c87b7109e1ecc43887bd0eba0d9c6e183d184824baa1b3d31903f236ec04181ef1b7a036406393011b5e364a140c6c70d7605141408e1706ce10641d98369070a2fa46d08e0701a236c41d98145263207f4729810106d20be406380c100b21c1c5ec838907a209f411c823b0592484c70192031b390f460e987050f6e1ecc42788710efe1fb40a883d10ba2175c39b82251829381e1b48be90202020c17c81d300b249c47298e07047609f43db87b3109e21c43b4877f0fda02dc0a885dd07a149c60e9836905f22fa404180c9018e01640f792170f6e213c3b480b7264647ae38284d7263d36861408e1706ce10641b481450d8e1aec1d9838517d2016406d8e011b4236c48f58e7a9b630da46d88be8a3d7020c17c870723d638d41c48bdea3d7074c06480c701821c1438382c9005212bc8f184d71cd9368602c82f906d2036c7008be90106074c6d091eb0e36136498e4e51a63602da5f4c2f92632074c06480c701822fa494c87b310e21fb41e8871b0d2a37a2703c0c717b20e249098e2b0596381a5ecc7050e0e2f645ed44198832392a704c2fb00b2036c05b876510e21ecc938827e9c03032406386948833031c0a2828124c637ca1b3c281028a4c640638e0107e60d9c6f092631ba90fce0f781fb1be90d9e06381450502380470483ef1c2e03247289289037a020c0e980c900b21c141b38e5d01ba134405b87610ec61d94440888310e21d2440887b304fe19348b58e5b0b321274209800706d7119c237806886cf4aac1b58367037a04040a28059083209fc3db884f24ea396c26a83f28833032406386bb0d8a193434c8e650c9e398c245856508d50fce04181d300b21da439d80b701b64cfc1f980150fee106420d886b910a21ac35c52ab837a074c02c92ab04fa1edc427877f25da05dc72f52ab8192031c944c2fb2555394670b8281028a0324063870724c60f941b28da105f64c8a6d0c059028a074c02f8da09c1339849318dfc9c03051436386bb076636d61c292bc9b630da417c814503a6016402f81ef1b43373c976877d10c61ed490b4be99bce07bc6ea4bd98b8e051435d87070d8a2f8c2eb856517b11d46382870726420ed41df8c668e6f1c143838be919520f2461842818ea2385c384870705020d941f2870d03fe10440fd817301b24c640e980591bbe394c08087371c0e36543a488810eee052c2aa8e508e6f4c646ef808302e603640e9805905963684715873705e602dc26a92751c99365602c92fe8ea31d440b980d92632074c02c8db51b2a4ce46d88de11c7a040497692df0eee0704440933d1b461d240339203006638226d8c1d31b6a36540b980d905f247ea6cacdb526321d440b980d903a6031c02c8dd91c320404976928925be1dec6cd81bf10e236c43f68d951c02384c17a933187120f3a6dac7511b6a385a700c05926020b4c70a8e0105de00cc18d806525061f22944d3191bb2020c3a8817301b2074c0e082170f46218c3ad92889baf04040419331035136d698c83691bc2020c0de80d9028a074c05d80c100b24cf46da8e5d268200b40178033006a368c7048e590142480c25b930f1cb60bb426791e28ea305cc06c81452632074c05d80c100b21c1c1f7875106ca0f946eb83691bc2020c99e81bd1b6a39749a0802d005e00cc01a8da31c1239640509203096e4c3c72d82ed099e4d168f0806ca6834c646f0810103fe05140fe817301b2074c02c870b0e0a1c24033874911021ddc0a585530c5217ca6dad33d26323784080808303fe05140fe817301b2074c06480c100b21c1499f80670e9222043968777002a052c2098553095e17cc72d85ff1b694cfe05d80c1005a00bc01a8da3267e39626dad3191bc2020c06c81d300b2019c3a4874d110221c439687a1002a086420a8db51cb106f606380c10e0e08e412081bca67b11bc9a08e5d267a39649a1c4791cbd4d0623e8e5ea67b4c646f08101010605cc06c81d3019202ec02c933d02961ddc44087550f3a36d410c85ff0a1a12f49448da29b6b02ec06081bf038236d46d1804b267f12f4050533d8192154c99dc41d08c94cde06c933380b201b2998c7050f1a1e2c43888830ef61e7c0a5932f8432386e2a985ff0be5375e1f787070ea20d941f28e19076a0efc98c8dd903fe02ec060870b0e121c1c55681bf0382083c6d88d9b18da012c0508e210c5212f42818e1b08f2310a3a8c17301b24c640e980590502376404192ed0eee1df444088630e921d9c3a880b71bae380497fc03300c9375e06c80bb01820164032802d005e366c901809f1c2a0b4c9484daf805e4cda3a8cdaf1c4607ec70c83f125fe3852140c17301b24c640e99339265e) (q (ReplayFast.packedGroup 6 0x48fc0e980c9017601640e08db909ae49d46e58da502e6480c7058033047a0acc3de88710e6a1d343bd801500ce485c209846f0aa611926dcc1c1016a06840d1870723b236e46d584cf05b239d462582b71c22488c3de88710e69484e94584d71c710fce70781fb037a4bdc98983f31b7f476c94443f39c1e07ec0fc9313263206f497b923f03a6016438280b70ec21d8c3b28881110621c43a4879d0f7620443bd920522d636fc1f98df71c12127a6dfc1a1034607e40fd8ddd263206f497b923f03a6016438281c11b7e05cc90b92ed0aa60d942f985ff043a05cc98c81bd25ee48fc02c82b9257a001499e80669b7f364c9018dbea40b4c640de92f7247e074c02c80b70eca21c43bd876111021e746ee8e2d251637bc6e18e392426480c91a4e0fa63206f497b923f03a60164383929925fe383c0fe93131cae0bdc05b87610eca2204438879d0ef649c49028dd1244237f2902d271037a4bdc94c93191c1e4c4c72b82f725fe48fc0e987050b3245ac6fb8dcb02e64812938c1a3263206f497b923f25fe074c02c92992626395c17b9271016d4c4e0de80c9018e4ca2707c1bd1c1e4bfe06480c70e0a1a54916932b1ba9383e0de92f7253207dc95582f507124c6470751d98e0a4762955c7051cc245ac2cc8e5aa5334a2c2cc8e34a51338b417b8e649b7736ec0b9932f242d48860b9821724424bb2938c76311061eec98c81bd25ee48fc15b5263816e1d84440874900d1376e6ed81a89b6737bc0df8db2a4830e240d78ddb801e0aca6dfcdc31bb636fa90bc05902e6052a6edc23d0565375e98c81bd25ee376c0e980591bad484e0de92f71bde4c646ed81d300b236740e091ef1c6a375e0fc8dc302e64bb46eb83b5042d47be382871b0b322bd28edc2f5264d44ce0b98dd69bc34a0c40e4ddd837a03240638de11bba38f4994800a9bbb378406480c71bba395434a8e489bbb06f497b8de11c520bd498c8ddd0712383e91f81d300b2383a704c2f50712004c15c4de18192031c34a8de09bd3135c8f74de1837a4bdc00584191c124c6491f81d300b21c146f091331bd237fc98181eb03de374c73d810123b602dc3b188830f1606bc2cc91d8a267016498c81bd1c12002c97b8419226637828f7c70523d613649095133a47e1c140dc91331bde07bc71a871b1aba1664945513383a61c141c491330e3647bc15b87bb11061d8c05b91eb242707bc6ea51ef89ae383e05b876311061eec15b4de1a5ee48fc0e983f31bc238b47308281016e1d8c44187bb10224c942cc84a300260ad2704c1bd0192031c34a800b1c120fc47254e09837a0324063869500161c2438681ff081a4bdc20c93190e0e383c70493031869382698c81bd25ee48fc0e980591c11383e98c81bd25ee48fc0e980591cca38268f18e078d1632da6f5c17325bd379e0b992ec9b7739840fc8dc89b331d8405b4b1787e20e2458b4419a65a0bbc71641bd8192031c34a81bc87a30e2463042818e0a135492041bd850207dc0de836786ce0bec17e8e1886cf389c17c8e64837b106414081eb03ee0d9c98c81d3018e030402c8707037a389c6f48dff1cca39ec8ed8083016e1d84440874907a238e416482491c2236540bf8e7887a34c646f4808303a601648ed80b70ec6220c3dd83d0837b106414081f706ce4c6438281bd1c4639846f38d991c6a0e246dd8dd989ae37568b58e6c9b77366471a82412632379c04181d300b236c605b8da18ec6220c3dd82b89b334c646f3808303a6032406380c100b21c1438382c9005208e412484af1c1e39b401984d717b202dc3268761110236ba0dec419050207ac0fb870d0e0a1c246cc840d1b4236ec6d881bd1bda386470e8e150e3637620decdd50e121c340fb81eb081a031c06087050e0e08e411d81bd0592484c38d8def1c5e37661f885991951375626c81d300b2020c05b876710c621343b288710f661c2438681f703d610345ec827d06ca37ac38d8dd51bb237dc2cc87509bd7193426c81d30192031c06087071cb638b42cc82c9005211b42a986870bcd375638d8dd907e237543a84dd9810613643828ca91c1237562cc8e3e9b771c24386828103ee07ac20684d92632074c06380c10e0e37646f08dd51bba376c38d83f10592258c11c8e089b431c24386828103ee07ac6cc840d09b24c640e980851b4237646f08dd51bba09041f88e089b3336640dc4daf8e920daa6ccc4d908320a040f581f703a6031c06080590e0e020c05b87610eca1d9c440887110c61d243d9884d1b4236c46cc8ded1bea37dc6f78deb0e3616641648d950bce009490b816b0aa60d940b24d9989b210640e98059010602dc6d08db10ece218c426876111021d243aa828103ee031c6dd871b1b32166471793011b5e36926ddc083018e38b49808daf1b45366620c81d30bc6180c71980c70e0a4c041658af5041207046ca8d989b63032406380c10e0a1c1c24c84af00520b249454da189b210640e98059010602dc3b188830f760a040fb808317d238640de82b497d31c1c38d838918e5106614081eb03ee0d9c98c80c70e0a1c1c06c80db01a203746ea8df51bfa37c46cb8df9260247b46f78df707121664631428186ce0a0498c81d3018e030402c87071b7637046e8808317d24c4c20c8dc3059200a47008dd305f636845ec80db01a24c546e24da18192) (ReplayFast.packedGroup 6 0x488617e8059016e1d94438877b0ec222043e283b3034e1c1436386bb2442032c2fe85531b1a0e1472192bd0635390e02c930f1c8637140bb814ea44302340d3870d0e161c143848707058a0b2412482e709d617e4066922101ce18a298bc08d1c16069c98ac2ff26271c2c382870909d617e406680f701e618a2980c2fd0106077c0d387051c26363427593011b8537ae70592950766069c38286c70d761c1c71c8e6f011a4b447139313099e363473a83851ba6447c95e810106d237fc5ef81a31bd54c4e71c808d25a2389c1d9836703be020c0d387051b1a13ac6e993018bfa04041b4855324f94bfe3b288710f661d8444087491c7202349688e2707660d9c0d380590e0e4cd417f823b1b2a0b2413e816b004a0d941b481611ba54a56277929525d70c3c34a5295834e13bc0ef9295257e36340de8e131c66370c0bb92c986d247ea95fc2ef05f2385295bc70509de17f42a981df010636340de8e132512370a94ac4ef25f94a26080836924f949d626f80cca4d70bfc9804e0b9c16394a91ac08f09ba03dc0664e0b8e0a45ac70551ed805e025a705c5991c164a242cc92351c5e47b49355235a3da382c2cc82ff1c7e1a7c7374e0ba3da166473792351c5e0bdc91681e10106016470580b701b2036c6fb8e3f241a2fa472d4e0ba3da166473792351c5e0bdc0f081a700b21c1c3b288710ef61ecc9358e5b07da0d9493a8e1d1c16002a91ad1ed0b3239bc91681e101064a5491a82faa52b036c0688e3f26023692944d2a71cb5382e1bb920d1b76379c6fb4c6d9cd21c2c38487070c4a37dc3028c6c9b5f020c97542fb80b21c1c04692d105923874014823904920bec70580b700661d845ec88810c9a36ba93ac05923c949ae5f48e6ea46b03148f685991cde48b40f08083034e016438392d105923874012823904920bec70580b700661d843b2888110e21d243d9806504fa05ac1b2816107da36ec1b48e5aa3db1c148b591eca4474a0c3de51eda4d647b404180592446138c93a82e9061e0c2c71192351c6949d694e9223a4d639b404180591ce60374267929501960ba418783110616388c7308e350482077c911526ba52a16648f680830e0a45ac935527181b603446cf526b86160c3c17480cb00b238bc70e923584824ada911d2b517b148863868707011a0b1416480cd049248828f6ce5323da4aac18885991c9a13a434a520586221a528f6c599034a020c383838925320234968830b059208e4902929d23d9488607582e6a40b1c1c046830b059200a438284e9095d47b602c8e691c3a13b406e84d105f21a6462fc64d17b107f61748694837b0c2c34a41a783721c1438381fd03da07bc0d381bd18be375c7304c5f834e1c143838c63037a069c0fe81ef03da07ac38286bb0d8a0e246e4856524d6397a0dec0c7019206f434a81a703fa07bc0f681eb25ee1c147168dc31c6a38e438d8c5f1a7e15547194c5f83fa07bc0f586bb0d8a15920d3c1a701a20374064927503fa07bc0f681eb037a4bdc06386bb0e0e1b14955929923da0e2434a83f3240a39b438d85651cd6155462f520583fa07bc0de81a701a2037497b929903da4aac1c481eb23da1b1c35d87070b3239dc0bb8a0704424afc61a51ed9b76364c8f68dcc9c1f38d46ce8e310b3247b471741fd834e03646f941a783724c640de92f7247e074c06480c700b2069c0fe81eb03da07bc6dc92ff016e1d8c441878b0f762044994870522d648148ed8101035e0e2470752058e0a38b471a8e391b671c6c6ae41fd9c0207f40fd81a70e0a1c1c6d9920522d6375c95652059b66031c06481bd03fa07ec6dc81f9034e4c6497b923f03a6016438280b70ec21d8c44088830e921e2c3dd881122d6476c08081af071237d472d933d02e6128c0038066a3b737246e591339c12128a6d9ce01018e03240de81fd03f636e40fc92f7242648120fec1bd25ee07f47008e5705ee38aa0fece01037a4bfc0d3931925ee48fc0e98059016e07f40fb9319037a4bdc91f81d300b202dc3b188831022069c382916b1b66004408084a31b9536ce6f9870522d64c640de92f7247e074c02c80b70eca21c43bd8763110620443b088810e92069c6e3921702e6154c6d984a31c9936ce06480590826001c232846f00cd07f63b38863109a1d8c44188110f1648fc0e9870503fa36cc0d681ab002244cc1c4916b0946396a899c76710c621347168def1c6a38e438d85e30c0638ca6d9c1d30e0a36cc732cddd1c2345ac707c4a11cb5377638287071baf0e246314db38e0a38b46f78db31c6a38e438d85e3041e082465492c914a91dae3b580b6834f4c640de92f7247e074c06480c700b2069c0f681ef255636e494c92ff1ba302dc3b188830f760e2415b4dbb9ba216646e543f39cf616648ec41a7837a074c06480c70e0a383c0fd81f907e636e40d38dbb22d64ca495683891bd2375c6ee4de99ba6135c6e54dd780b244ca6ddd2f72652484a6dccdb905ea0bdc9948e649b734bdc716932923b5069e1f98e0f263206f497b923f03a6016405b876311061e2c3dd8db91bb6383c1f98db90eca21c43bd876111021e740fd85c703a61c140d383891b7637d26dcc76510e21dec3b088810f3a07ec0de92f71c5a375c6f743f39c1e07e41f98e011b7237766f48dfe9b7306f497b9213016a06840d18ddd2632)))) (q (q (ReplayFast.packedGroup 6 0x5ac1a5811d027636da13fd1db1c1609fc04181a700b21c1427585fd25fa154c1b39344a523220c4084e0b9c16476e26684d3099e4bf48ec4e0b83be09fc27881fd0106069c02c870b0e0a1c2470585fd0bf2154c97e8367016e1d8c3b2888310e21eec408877b265638848b58d8d2512476c314930101e6497604682ff019912b604784ac9c1713ac13f4c5fa63a127213fc1fd01060164382827f1cee382c7308e1903c245ac72d92fd06ce02dc3b087631102220c3a48811093a104c009931d08de317a73bc70509a2133c6ea4e0b83be09fc0fe8083034e0164382870725fa0d9c05b876710c621347058e231c4e1c6c63389a10bc60e243028e131bda0bfc07980cc9c171c148b5808303be016405b8763110620440fe87071c1611f492e8e770712319c9488e789cef1d8c441881103fa020c73b92fea4bb11bc04181df00b2104c0098c5f98be119a705c70522d61d8c441881103fa020c3838e0b24ba0e246338e572523128c948525d8e0a45ac3b38863109a1d8c441881103be07f404192ff24ba1c6c2f186011c660bfc24e82faa67b016405b876111021d24034800517b14ab6079823084ff07f404180590e0a133413f8e6103c245ac2768e5b06ce02dc3b087631102220c3aa87bb102212740038013255a0ad471652ada4d6025c6d1427f899a07f404180590e0a1c1c0ef84ed06ce02dc3b18883102245ac704827f1cee0e242518c6725231c6c7364e7789e21c2c382925d0e361274682928b24d6131a13fc05903fa13b4266808303be0d9c05b8e090ece218c426933d255a11f4237876510e21ecc20980131cee154c234864d04fd39de0ef84cd0bce39da704c76311061eec04192ff1c124a4299ec7051c4636cc71352ad8e0a45ac3b18883102207f470592911b6613340fe808324b94a463b18883102213340fe8083093a476292ec4a31cd9179e38d85e69c171d84440874926390f4627887090e1618940fe87050e0e39ec6ff92ff0c0a0f426f5cda324d638b20fec1a71c1637ac0fe80cf01b2036c06880dd26b24d249a58303241a02246fc912d89c203320fece0b24ba07f4896830d2536002a896c1fd24ba4bdc99e8deb0e0a38f48b592eb08324ab49ad41fda4ba07f43828e0b034e4cf42fc8deb00be1c1c180935725220fb41bb912d01ee373c0cb934d113a068c44b5291a67a49741808695034e1c1470585f91ce237ac9569362a4bb4a449b0925ca6cf1e7410e53658202485a9b0d3610e0a382c0d3933d0bfa1b1c35d870706060fb42b08380a6c34a443428deb0e0a4d849aed16b25594a4699e8e57240a382c6f5933d0e0a069c2fe85f903fa4bf42ff85530106017c70c8e5d1c7a397c9ac8d8d037a447c9488dfb03aa372471681010482485c3bb877d1102218c3ce87bf0432068c15c41fda67a37ac0fe92eb1cae134c9ae800b1c7a0bc49ad535da67a382c38281a70bf207f4278870b0e120c049ae933d03fa4bac72b84d326c736e49ad41fd89e2382c0d3933d03fa395c269936126be497a9b0c36726b54d7e38285f90e161c249aed20d0c514d6e7058705034e4cf42fe85531bd6020c02c93459b1a372472f810103ba05dc917c0b7245e052a0fed33d03fa37ac99e8705240a4d148b584cf1cb54d1670581a71bd6020c02c8d8d1b92397c0ee817708fa4d129acc7051cba447c6fa526d83361c1c0ea926d1bea0ddc1f653578e0a447c9068e5ca6ab1c14257c08f095d4d4e40c84faa6a31c1c923533d9c16138499e8e4ea48f491c3438c72a67b382c277869d1cad37ae70581a70e0a1b1c35d8707076637ac06780d901b6034406e9349268e0e249a5808909d64d3499e911f1bda36341c2934f1b794cf61d985c70d8e1aec383925b26464cf470f534f86d22f7a9a6c30101994d2e3828da7223e365a9a4c7051be2447c72053478e0a4d0488f8def24d6365a9a0cda724d638c299fce3924d636aa6f5c70522d637aa98dc4d325934bac8ec523588ea13ea738c08f0e0a12bc20f84ad060248d406680e9046d37ae6f5838903be382c04181a700b21c1498d84cd0bfa17e42a985ff1ce236346e58e6b020205dc0a587770ef62204438879d0f1a06a496492eb1cde134c734911f1bee08740e083f11b4a38fc044830126254b266e582f525923872738ce0b1bd64c6c266838905ea077c04184d7099e39c4975932b0efa218c3df82b69ce31c1c38281a7099a17e41d986c70d7639c497e931f1c4e363499ec369070a2f7a738c3b30b8e069c38687050d8e1aec38487071b1a0e1495e8c35081a08ac88f8a07264605dc738533987e230d299ac06d265f4a1410e532b8e0a069c27585fd0aa6016498f8101029605dc73c532786021a52992d3210d214c8e92d8dcca643016462f531f9b1a374a944c1df01064a2298ec059000e01a298dcdeb05ea020c0ef80591ba14c5e3dd838905ea020c15b531589c213bc73a4deb8e0a45ac6f5522187e22aba6f5c1df1c16069c38292951bd6488426984d724263634734808d25a237a488f928106d237dc99c93151c7d48866f582fd03be382c04181a700b21c1405b876510e21dec91092f71b1a13ac6e185fd0202154c0a581771c6548866f58e0b26024c5c70581df05fa020c02c80b70eca21c43bd92211c43069c02c87051b1a13ac6e085fd0202154c0a581771c41) (ReplayFast.packedGroup 6 0x37ce0fe80832481377697b8e311b9b138c9754dcba24239623e2c1fd1bb9001e24e872f010601646e58367016e1d84440874903fa1c140038e5d1c3245ac72d87c52242396401a934300d11f1605b876311062044326925717b1001e24e872f010601646e58367016e1d94438877b03fa001c7138e211c16388a003c49d0e5e020c02c8dcb06ce0f440fe87051b9a1f1432691e90106016405b876111021d248ec8007224201a473384791cf137363828e7523d21f1605b876111021f1414183650ea20c6a6e5c49d0e5e09fc04184ed1b964cb46f98dcd1c3137ce0418059016e1d8c44187bb0f1607f49204dcb89da372c0de8e2c9b97127439784ed07a20bbc0de928b1c26020c02c80b70ec6220c40884ed03fa1a4492b93208e5f077c0ea93591bd10f4613f925f07a2127413f929f1c810f4624e827f1c8207f404180591c7a077c1e88e4905fa02dc3b18765110621c43dd88110ef61cbc6e592f7226638a26e5c4df1c7a39240ef81fd1c2a37cc7058e4487a3127413f8e4109c607f43828707037a0f4224ec49d099a134c26791d92636481426984cf23b239dc26681fd034e1c1436386bb0e0e1a54185928b22d6363472d8e1d070a372c6f2c38906d22f6a397c7051bc9127613f872f24bd001e0418059016e1d8c441881103fa001c24e4df3834e1c142fe85610aa6390a6f3cdb31c891cbe94b872f1b7313b4975472f834e1c142768db903be07743974db99bce13b40418db91c3206f41768dcd1c5936e604180591bce0bbc05b8763110620443c584ed03fa1c143488db9071206bc008800f2642127493f4db989da1a4434a830b1b72195423f8e369bcf09fc0418e3d03be13b40de92eb1c52385495f8dcd84824c926dcc0831c264ad499e43d1a5f2318a1bbce3d2602392213fc1fd034e1c1413f830106ee13341e88695245a395c26b92ff0e0a39cc7348e710bf10f4626684d3099e4b221bbc27f0602069c1e8837703be49b490693571bd10dde1e8827f06024bdc0fe8083034e016438287071b7248341f483ed07de0d941bb8de70d2a395c6f982f7016e1d94438877b25fe37326f9c1a71c6237bc6e180f702e6040406692df011207046ce4de781060164719923d05ee02dc3b288710ef6137c6e6c0591bf2379c6e64db987a209fc18092f703fa020c0d3805926061a546dc80b70eca21c43bd93271c2237cc98e53279cba03dc6ec80cc9be71c143838df2a63b1c1471c8e2d1c621c6c07b89a101994c0e2758e33247a317c2f193018e0a1c1c1c4871b18cd48f627684df1ce938ce26f8e309be70e2463389350e36033407b8e749b7f13bc2718e7287a309fc18081a70e0a36fc1e881df03ba49b4906872f9bd21cbc6e443d187a209fc0d383010e0e0fb41bb8365241a36fc97b8df324790f466df827f060207f404181a700b236e405b876510e21dec1e88e111cc237649894e11a5ee07f40d387050e0e178c2fe8dd71c13154c02c85611b8638cc08081770295178e38287071bae38d21e8c08300b236fc13f83011b7202dc3b18883102207f43828e091c2236fc13f830125ee07f40cd81a70e0a1c1c1e880f3019a24d44d0871b26050f463b38863109a171c13f92f703fa1c1438383d10e36319c2f183890c0a37ba704cdbf264e09fa6dfc27f06024bdc0d387071b7e0ecc90683ed24da0d941bb84ed1cae37ce04180591c560bdc05b876510e21dec6e392ed02e637ca6dfcdbf09d637a26dfc27f25ee13b46df81fd0106016438280b70ec6220c4088e1104fe4bdc2768dbf0106016405b81fd0e0a1c1c7048e0b1bae13ac71a4e0b8e0a36ca6f4c1df03c2398213fc27f03fa382c6f48303034e1c1472792ff81ee266c0664de99c1609fc0d384f126be37a291ec6951cad382e91e827f018a0c0c0d393131bd337ec278920d0e161c243128de91ca537ee9068df29bd307f43828db78c0a3542141c283016d0bee17991e484ff1c1417d827f099a4bf49ae427f84fe0bec72e8083034e01643828db71cc24d6427081d525fa17f41b38553016e1d946c688711b921dec9b24db784fe0bec72e80f71c3207f404181a700b207846db92fd06ce02dc3b188830f76376406682ff1c5a090415a4dd98e0a266a6dbc27f05f6317e26f8e5c85f709fc0fe81a70e0a1b1c35d81df05f6133462f85f925fa17fc8b58d8d070a37a43a88db725020da460b4db780be1c1473a932b1cf2447c3bb8dfb1bfe22049b34c5f8e0a317c9168dd91cf5317e26692fc85f7077c041805905f613ac97e8367016e1d94438877b1c420bec13f84eb03be020c02c81a703fa4bf41b380b70ec222043ce87050bf217fc2fe85530b8e017c36386bb25124c8c88f8d8d070a36f46e7875104390bee0ef808300b209fc6db92fd06ce02dc3b38863109a1d8c44188110ec222043a481fd0e0a1c1c7058dd70e0a45ac0ef8083034e47bc62f928b05fe0bea8f7ce731c6a476e07b925c98bf077c0fe81a70e0a1c6c4d085e30bfe476c06682ff1c62317c237851298bf07f40418c5ea3b703dc07993411bf238360e091ee9c17077c0418059016e1d8c44188110f7607f497f913323b136de0ef827f03fa020c02c87050e0e031406584ed06ce02dc3b088810eaa1d243d384df1ce639d438d8c67071238c49a082cb059200bc706801b004a08e46ca82590126)) (q (ReplayFast.packedGroup 6 0x30d23bece131b3a370c6f785e386d2070454a42838d321b0c35d8707054a19941418389248e389c6e983690ef90a0e71c8e130506193c71b43f38d8e1aec3b2838517d207f40e980c701821b0c38385e3059649ac164802907e624e44b3c2a50cca447249cc0070e0a35ec6b98d8f224e362c1b4893887e7020c36186bb0f6a0a9433283f28bc7259c1c485e30ef9259e71c8e131b860da44b34777800e363c8938d8b1aee4c046be926b1c1a35c23b2c1fd03f207ac38687090eca102c3bb4c478b324c046e54be99c0207f2141c1ef0106074c7188def1c26370c26780e100ba0da414147c58e121c2c31280070e0a1c1c8938d8b1b0e35dc3028c608d33001c6be83890d3107f66ef8c6d03fa023417f80070f8a360c72b80ef019a0a946db8c5e8f8b020c63681fd011a0bfc93582cb0d8e1aec0ef93131b22368c3e2838517d20a941f9c70b098e311c1f9926706d2387c3508e2487e7389c1b483f297d31b0c35d8be887e71c141f98bfe9b47001c3da8d849b2303dc93a47c583fa023438382ff05924c4c012926b0e1a1b1c35d870906fa05840c4818b081636443e28da28f6b001c6c784d71af601743da4da38e0e2a6454383b9151135e607b912c98db07f427682ff0d29311e38584c70e0a1c1c6dd8c471a0a0f245ff47b5800e35ec6c38d791ae20be401c80d70e5f492c04b41fd83fa06e40ef81dd1bd236346e441fd8e5e06e40fe8e4b0d8e1aec1c287b51c2e0da46e345e398da178c9808e5698db16646dd83691c451ed61c4877d8e0e2f7a34cc0070e0e35ec9a78d7283fb1a640dc86c70d761cbc1c281fd000e1c146be8e2d1c26370c71c805d02020da44b384eb0bfa154c0a8877d10c61ed414f8e03047609f25f4c2a50cc9259e3828e35253224e638d8c1a8d3306e40d383050e5e1c2c3828709127213b434c865517d24c4c2fc85fd01121184263862903fe31b49ac8e631cbe11ec4b34be9834e0c14385870517d203bc0668089098e31b4955897498db1c1c1c4893c97d31b1c35d8385000e1c143838d7b1ae6360c8938de492730c1436386bb070a001c6be8e2d1c26370c077836909da2494066472f9c5606e46df8c6d1b9e38ac6d381b918da36346df80ef03fa1c143978df525563764066881115e207046d1472f9b1a06e491f8dd112722fa439749398712363407787050e0e135c49c8c63127a166498b80cd1bfa220c3b180b701a620446d44dd18712363407787050e0e37fc1f98935019a204455181c11b55372e73d870b0e12372a6e7d14b031603bc36386bb06fa058400f83210199372e3128dcb1ce931b6715870b0e1236fc63684eb09be187c89e4db78d42398a636cda7247e38ac6c684df1b6e396c7368e6f07121c6c6364db78e121c2c31284cd03fa36dc7308e231bfa39cc02e80e11ba136de38285992606372c6db8df49b971c143838389260231843028dfe9b7f001c38287071b060e246318d8d224d369e27692fc902303bc18e924883fb07f417a82f31c3107f60fe8e2c8f8b0d943bbc5e71c9a1dce2cc8e528e6f218c3b9449d89de4baa1e8c3f1042d0a061b48150800f001c0dc41fd85f2384a0d3c4e325f9001e0d38007019e036c06e81fd050249c4720808924be0dde1889292850307f400380d91bf507f600380dd01b603640fe8281093a0f449a483771c890f460d381fd000e036c06880dd07a2033c38287371b46022426f80cd063a2d2239bc7c5093b07f400380db01ba0a0406c8705093a4d2471e8de71c91127600380d11bd6001c06880d901ba4d1c140933f034e07f4382849d1b6647ba24ec1fd000e036c06880dd09be0f4638287071c8239746eb93408503001c06d81fd0e1a1c2414084e325fa38f440881a70502138c97e8007019e49c404480cd061e1d92140c00701ba034406d80cf034e39046d38305011209fe27680cc800f09fc92f8281000e1334902428183fa1c1438383d11bae001c140870526b90a060038281061e133434a42818e6e0f4400380b3016a133424e81a700b2017c3828dbf0502386473085fd26b2447c2b085531b92373c08092170eee1df444088630e921ed403291f3006a19346e54dcd9b1a0e126dfc1fd04fe36e638687090eca204620485e68ecb1b1c35d837c8ea308bc311473787a2001c266849d03fa069c38286c70d761c1c72e92eb0712387c8b58e6909aa4c8c92d8369070a2f6a2f3c7510e6d0f46003827f03fa069c38687050d8e1aec38483d1245a10642f38e5709ae484c04692d10e5e447c20691eb22d636341c28e5b07e21cda397c7051ba9179e003849d0e0a39d426b916b1cd1106672a8e4887a3001c0de8e2d2516135494a8e34837b13340de400784fe497c0038311093a0f4494e8db91c3d0f461e8841905d6069c003870706220fb41b2849d010601648f287b7109e1da405b81e11b7e1a5220cc3d1093a001c188929f034e1c1c1f6836507d20fbc02c8e31011a4b441648e1f04720bb48b2400787a2127413f81fd01060164382872f000e4bdc20c80b70ec6220c4088e651b9a1274397808300b20f4413f800725ee106405b876710c621343b288710ef607f471c8e2d1c624c0c2f3922b0916196423545e79c7207f42a98e090bce178a6e6c49d0e5e020c02c83d104fe001c97b8419016e1d8c44187bb0f1637746f98dcd1cb9) (q (ReplayFast.packedGroup 6 0x103c38884068b6b178c82f439b982e309c5f785b90b6a0ee4366871307362f7a2f1c3691f5512763438d5688331fcc40a440d91021e221b3c8710f56096a0dec01525961eda0a4c0fd02da05220d3d3191bbe392c0d381ff037a4bdc386840d08320a0c14e829505be39341b3849d0bc61c1488f92691cad178e7238e490d424d221b3c3890e0a1c1c1b38e52883306f497b8e2a881b06f41f9c29905050b2e0f580cc8507001c6c041a79c961c340de81a70e1210341418295053a1b0c3224283a5ee001c1658d7e834f06f40038283034e06f414c80071b1e001c97b8d7d07121c3438493510516102c1f941a7837a0c0494d81bd000e069c141c2991b05069e0de8007034e0a646c241a7837a069c14c8776834f06f497b81a70532001c6be83890f8906f60de81b88503012488d41bd9c9606f40fe870505020a0c88f8e5724d238ea1f9c70707124c22141ce4d07e60a040de84190506394a20cc0070d8e1aec6c78e7b0b32179c8a5838487e707f45f4431381aa478a141c7050b3236ca140c1bd03fa4afc38686c70d761c2420682810626387471f8df700ba0fc406f82831cda07e43da431385021c2438681fd081a1b1c35d831303f20e1495e92b8862707f41f9876885031c2438681fd081a06f495f81df0106001c38587050502361470e8e3f1cde37dc02e83f101be1dcc04682831cda0c4c20c85f90c521df43d188630ece381c05b4419899a1892189cdf70bc63692141cdf71cde077c04187050e0e48b438d80b7195230e43b081a311021e7410d86031cd50a06384870d03fa10340de92bf0e0a0a0c20c83f306260a046f68dff188e317c2fe855306321a6262fc4e10d4a37e2623c6c70d7636343dac38525711a668f586988503023495f81df0106001c38587050e120fc406f82811c4e35ec94087b50bf218a43be87a310c61d9c05b805b1b1a37023dace2709c2490a140c0df07e2077c041828109ae189602e91e28503017406f83f1011a077c04180070e161c143848d8f0c4a17e42fe85530c521df43d088710ef64c7c08082808efb17fc0728043043a05ac05086c58a0601f2312c05d23be4c52189c5c7257e1c1418980cb0bfa154c3128ded1bfe47ac6cb80d50d334a246c68dbc8c4b0fc406f86250bc6366a312cabd038236ac26b928924b2364a1f9c7090e1a07f420681bd0c4a1b1434c877d07e6388a3bec0e500861df40ef808301be017495f84d7016e1d84440879d07e60fc43da848d00fa05ac10e85ff04f11ed63528e728efb0fcc73d46c5800e1c146c78d77224e362c1f8871b19511896384870d081a189434cc3f31bf918961f883f31b52178e0e08abc88334afc0ef87051c2a37c420c805d07e639142f184eb0bfa154c3128d8d1b8a4c3c08091ff02a118960468707047208ec16382d31c09178e3828d9f01a60c4c06585fd0aa64a246c68dc4862702343868707242a0b12141c7090e1a07f420681bd0626178c14182cb0c4a022407284eb01991896384870d03fa103436242cb800e1c1c6be87b51aed0a0e0fe81bd0e121c3420682830d324afc1658c471c45178e36386bb0e0e4be47248c73186a1c6c95e8dcd1c8906f60fe870d0e0e178c046830b058a0b2412482e7037a039c13f85e306164a3a0dec5e303fa4afc0ef80830c4a387471f8df700ba0fc406f81bd23c518960fe85e306164a3c386808d06161c1c16282c904920b9c95f81df0106001c0de862509de0334072877d1afd1896384870d081a4afc0ef80830c4a1df4072827e8efb001c6bd8d7724e601741f891e28c4b001c38587050e121c1c6bf8df11c8a03942cc80cd09c618947208605194631841dc8d548bc738042f142838e121c340fe840d0d320a0a2f1c5e31c991dce71783891c7e1c343848707081a4ce46fb45e383fa178c3be8db90e0a447c3b94be98e1a1c242044b17835e0ace3c788630f7e0aca4b3c04323e91ed61c493388efb07f42f186990e121c34206877d07121b1c35d8707186a36346da477d8e121c3420687071c5237bc1f88c350d8e1aec6e692c08d8b1c3438382e30d8a38a46ce8def03820fc455e47658ece02da34cc7090e1a07f420687070d321d941c487691b72166499c8dfc8ed30fcc7224765812213c47078db88d331c3438382e30d320e243b287690b322c5c6fe47698e0a1c1c58c47658e0a1c1c6f88d9f1c8a07042cc8aa28d331c147148d9d1bde38d40e083f10b322ada2f1ce1703fa4afc0ef808300ba178c34c8389048238ec15987c1109e1da472784cf24f51a6695f8e291c62038c34c46c587122c6a34cc4cf256d178e02e92bf03be178c1c4824107e639cc26780831c8a038c6d845e39c6a0fce2cc8db886cf166458c42cb80ba077c0418283071209046d082cb1c8237e473980df26210b2e26780b701c603846f842838e121c2c31287051c5237bc71a8e3107e216643028ca283fb06e47258e4d17d207f406380c10d8e1b0c35d87070eca0e141f981ef050649ac16480290596259c0038d7b1ae635dc2f18d70859707f4141926b05962fa404181d30d861ed41528644850707f41f981ef0d8e1aec3b2838517d20d9c05d870d0e161b0c3628699050612343be8043054a0a7c03e8665223a44841ad80270a9205040c9493980ba4c323bec6c70d760e1438687090e0e1df41c492bd0816) (ReplayFast.packedGroup 6 0x20043f447d790021f5a3cdc8010f351e1e4008786907b216c42c483b90b6210a414c85b10511e6642d879889b7219c26d483990ce218239dc8890e751fce3f9885090431fcc41d48178fe62082405c7f310151eb642787ac900b218c42647ed90c620e23d1c8630f451cc644187308f8f220c40247a991061ea235cc86f0d711cee43486b889b7205c26d40158e76005239cc73900291cd639a80148e631cc400a472d8e5a005215cc0d900b20ae23ddc38903be0bd41e742fb80ba0bea3dbc10100b6487a3dac1d51af91ece37386fe8eef0e9c8cc4763811a45ea13cc0f104f11d5e07a91368953023c25440a78112029a051c089014512ae04784aa8593023416442c3811a0b0a162c08d05890b0604682c0858f0234163439f8e0e0e7a2d9c7050b6516de38285b68b631c142d840a18112028204fc089013d029604480a487431c1c1d0439d8e0e0e723a6c08b220506de04581b6836b022c0da41bb811606ea2dcc7050b710ef6212914e86d7001c6c44285800e35d205bd0ab050a1ed43f680b721250ade0bf8218816f0bbc05b82b71fae3bbc7ef8fcd0102090441e42b783be0adc02e87b71d5a3c1480a80db005e0fc40e08d7705734bcc03242b781060bbc8298ea7201a3c041c480db038200bc3bb40b7816e3f7c78290531d5a35fc7ac8c470386036c041803124ca1d2c4418757012902de6bf81eb05de021405b8f351fae3a5c018805d0482036c15a87bd0f7621c4441874d0f661f1c6aa91e5063605ac1de8161004e31b205bc0851afe07ac17781df07120adc12082b90f7a21c405b816102d635c205bc2ef010a0e2412082b90f76220c3b187bd10e21ecc3a6805d03be009c07d82b31b02036c05b91f3099a19346c1803106d5360e32684cd1dba00bc1b54d819d0a070c73e42b7810a3c047a980ff03860adc3b081a89aff07ac0c392008fdb1fb48494d7d810603fc0df81a88fdb1fb483f4d7b8c0e11f499a4d7782fe42226b9c4bd0a1d311e0be90888fdb311c3f6905e988f021417787b5050a417c1208c4702d6061c6b888710f7a0ae41c48fe89ae31d3475c8f691aab036c9324c4783d6058400c81eb188d31b602e80850f7a1eec43888830e9a1ecc3b1806923e602dc237864d099a119a623c0e70112027c1178c47075a0b7a630c0e70112028404f8231045e317e39485c322bd311e07380890142027c118822f05ba1ca488947b58f6a424a5f4c1eb031605823dac28520be1ed483f46fb8dce1bea58bc3670f791ed63da87ec907b0ad43dd88830f8e1c2a40ac0fb02060acc3e0c7c1038206fc76e47c19df2070c7a14093810a0e2415c87c1109e1d74159800301251c2e177870a8fe300e412c47ed9fd21ede120808505de0e243db82b88f8b40740df8f688f6f1eec44187c705de4074385c0df0e151ed6120808505de03b40f5818b02c203ec08187b50f6e3bbc06a82b50f76220c3e3831b07de08ba3dbc24105de0acc78781c31ed10ace04281df07120acc0d447b581da452c89e92490e521ebe1d684088f1702143d1879f10c6220c3df878b1bb51e3e91387ba8eef4b6415b4285850a1ddc855477b8f7a21c43d5878e8eef1ddc7f1905720f63e9404181df0712040402e82f904820da415c86990f7a1eec3e088711106213c3bd87eb0f221d9c0a8933107a606a40b583ef040e175c80c90a301da07bc117478f8072096a3bbd05f20fe0bbc3bb8f8906d209043bec08500ba475a3bbc241010a0bbc1c482b90f7a21c43d9805d05de16d48f2476783be01741b492ec850b0a14855406d80ba01b423687490c9a22043d7406d80ca01b401a846f2676434a34cc083162d0a16142869920ae414c7538fd71f3a0bbc042838900b2036c0ef81010ece06bc0d485950efa40340b983f10eee41cc3c787bd0f7621c4441877b0f3e485c70d821c8f1f0bbc3c44777820202143bb82b68efb165406d8059010a0bbc04881ff0f121ef43dd887111061d343bd87630efa02dc83984cd0f1e052c2a9851f2286166c30b883d20e241bc444847d0f26019c01881d08efb1eec44187630f7a21c43bd877c8f13021415b47778f7a1eec43888830ef61d8c3c4814a8ecf0e2404282ef0ecd1da62ea927d02a217643bf862507a517562eb85d51ca20f4a34cc5b50d311c2e1f8831a8d330be402e86991fbe021493b469985f20174041876903be0be43bb907a850b1a64142870b20ae414c7538fd71e020bbc042838901b60adc3e0884f0eba47b23bec0db00b20bbc05b85d50f1e052a385c3690e163e22142c6990efa1a6404181df050a415c8298ea71f3a0bbc1c48059056e1ef4438877b25da1e3e0bb9070850b077c041805d05f21e3c758907b1f4a3c241c482410202034401782b90f7a1eec43888830e6a1dec3d98763002a054414280b70826154c32684cd08d91e3e17c805d01061da417c81df0eef1ddc7cf47898baa02da34cd06b21363fd48428ec31e2e0bb4041824101b600bc34c82b48efb3f5c7778fdf00ba0be404092768eef3ab406d91fb02ee42223b9c5f90bf614b42db47698712479492a82b68ecf0adc3b0d2dd0f1d1c2e04182f906d23e947478f9f1dc6036c1c48241005e0ae434cc7c1109e1d7404b4625909e1fc2207c2f900ba077c998840f23c9179e38787130811103e3d988710fd90e6e2da839a880f))))) (q (q (q (ReplayFast.packedGroup 6 0x3c5c3e08389008a4b943de923b0ece3b8c0c491f49bcf0c14179824100ba20446f58f1c90b7077c0ea90248bab48ec3b3439b802a0c1406382f30482021402e8ded046a379c30b839b1d863b44767838903be13646d8439b802a0c1406382350c2e07f4179808500ba452c1bd88111e2e3c8478f8ee3071216d41cd84d90baa216a6f3c015060a02146f38deb10223b0c6f48ed09bcf005486b8ecd1e3a379c1c4914b05b60dec2da83a117bd37b618f8f0f1b5a3ae26f5c0851e2e3c846f4c38903be134c6d84de79d9a36b478e4db781a200bc6db4de581a2377e01780648f770fbc3dd83651afe16d26eec4d3101d376e2e287149baf0e2417a840d0f72375c00792e49bb30ffc18180e905b20ca26ebc38903be06a21ecc3d90199375618181fb1af1374e0fd8dc29ba308643d187389b9f04f40a1810706b5373629291d0802b00548494dcb820605a21bbc1f706ed37260b1802708c9371e1b282fa9b8b086404a92610f3d005600a907e857300bc0e082b89b870c448a44dc189d615842354dbf8ee21d6200ac0151fd136f69998dbb9bc213ea6dcc17f21751a262758464816f05d485d4015802a417c05b81d501be090404282ed00ba0ad439992530c9a4bec26686890c9e43026b8d2830ee248ec6b880669aeb037c0e280371ae936de43c80649b6b02541b3c3670eb136ce2e2854a9b57070c04a4da989be11926d3c3510fa21fdc1fa4da58c0e08626d1c4df0a19368605e80bb07d1367e16e87149b3b203c9044d9b8a7204aa6ccc17b2175365e19c834702751d762688fbb02ea439226dc14b261606aa00ac4db002a417c06d824105d63c3c15a93070eba213a6c9c065005e3c3a6c5c24124361ee413e92e506ca0e1c1f14d7b805e35ea26dc4db20391d860d4876125c9136e00a80db20be090404280b703da039c26d816b1b1536367b4817d2175362694180688f9313b42fb44db83da036c12082eb09b636243e482b507de1ef4941933310cf039c00390bb1b0e11f485c449582521254095477b8f720ad226dd03f01b60bac6be4495a55e147439d87ce802b417c05b8015092a40746c9824100ba0bac04284db0e660ad432687bd24a64c1c943875d04fa36341b28d7f1d1e077497d84cd0d123b44327c3110d2d136e0b580ed09b6011c03e82a30c9e123485c464f8d5a42fa26dc24105d63c3c3bd903e892b407400a905f09b63ae407180e7016e02240218495054605ac03e81ed0e661234327449581ce05ac021807d01c61252327d0e70c9e219c87444db802a02dc26d905e9b1f3da47d581712175136e0f680e702d6363a00ac01509b6364e06a8f0e89b7005480e84db1d71361e895823497b3185c11a44db816e07b407180cf0086136c8ac818d014208c428190b889b702dc0f68089019e417c26d82a31b0d1fee85f864f17b2430226dc24105d60ad43de923b0e66193407180ad00ba021426d818b1ed23eac85c903f217603fc01e814b0aaa1cd42a990bd0826138423644db8086038c067807d092b0aa424a90b8802b417c05b87fb203a090402e82eb010a136c73e8733056a19343de930724764a1c3ae827d06ca36346bf8e8f03ba04040a592a50aa613342368413083a005401d8ec89b1b39f46c08d8d1d091dee3bd82b489b707b426d818d01da363e12080851b17362c1174867862209fa26dc24110ce0fbc1d9914b0482219c02e82eb056a1ef4929923b09b5219e04288669b1b00dc04a4d879b0e42fa3fdd05f016e1fec80e8241010a07b4073886707de08bc0c68eb88ff71fec80e4d8b87de219a3fdc7fb1d71362602680e705ba027a3dbc2fb23fa1eda3fdc0b720be090417582b50f7a1eac07381ed01123da46c390bf0ff60a8c81f4d878d5a1a8c85c837721811fee01e825a89b70bac04283f71ed23eac85d87fb01fe07740a592fb0aaa1a7c35584da8f930bac042831b10ce1f240028d85a50601926c1c0eb097a028a6bec23d006635ee15a922300c935de01c823d1aeb025496b82b49ae304ac2b4814a9aab00e458bc23d162e0ad2636c7ff07ed108621184210d9d311e0f0880e97b30c441f5488983da08ba442c7d90f9d21be0e1886e910720f430448818efa058a43cc74b10e3498404a486d82e61eda3f5d2e524a61faa3bec6ef06f90e0e1b2877c816f417c0d380b706ca0e0c82f81a7016e0d94436907e90df03fc159486d84820bb43be4383a1363f8c83d82f50712090497287bd250e09f21bdc37b0d820e0a3b4c1e70ed117560f385d490d301646bd486785d648c2049c2f501251cbe040872e90c701745ec452381a64932290c5210a4521868a8856484c704cc13142b385ea0aca42fc0dd2469216e17c928890b30204978414983ae0522428c1d7242d213e04091ec8e670bcc399406980b201a2032c05900c901ae02c806a80cf016403341a9810606a213ec05d04f9025e0408096856b021415a41ab810606aa0d7c083035d127e043849e835b020c0d6415180b605420a5c05b0295053602d814c829f016c0a744a1810e128204ac0810129026604080988947021c251484d90f221b2421c87910bd20be43c882e901b21e440647dd90f21f723c1c8790f051e5644287948e6b21c439a483790e220da3d5c8710f551dc64388770901f22046cc472d91021cb2400c881101d1ffe40087fe8fd3) (ReplayFast.packedGroup 6 0x3ae23b0d01d01c242e228ec0af05660224181851d03ee40740708d912171147605480af203a038485c829f207e3eac12081011ed200f428e85d58f7a0ad228ec24100ba4a1c39a92510826193488e42b383da0ffc12082b50f7a4a1c15282fb24a20d943fd416580da417c2ea87670ef614743b081651cfa034c74f4165808a0904057838905664b9407d87bd250e02bc06782fb24a20d942f1864d0312407403e816501c2117488e90b88ef7175482f81170ef51d9e2ea811720be00543bd87671e1e147600a905f00da175475c80af019e012c05092030a3a040c0c4813d162e112403e477b8f163ae23b0cf1701a640922ead05f002a01b406780af0baa37aa371d0ab04820e2a2eac7c51d72360428e914b07de37b46f38f168a3b090415a87bd215617547d5406d80da41fa24ac74b0f52096a049c33706b501b682f8015012601b47f4849503aa074c18182f3048214743718ef9005e01943a4921b0f720bec9728365070e0fb2399c4eb08d91b8e28e849503a60c0c17983ff0dc5147624a87330a3a03a404481e103aa0c0c6e3902f09d61ae2399c1d503a60c0c1798d950e92362c1ff901c8c5b121c23344958c5a1252371cd8b0e92364a316c2f30c5a1d24120877a8d7307dc066462d9b2a480c81f451d9bb240fa036c09320be00540368ff50a3a1ae4371862d0e911b8e6ef8eee8d73024c036801520be147424ac2f30482125415a462d85e6090490d87b905f60f1c972451d85e6480c6be8fd280db024c82f801500da03a4079851d215517de43c80668a3b216c179824107121254972438b90de3c3a0cec1f902c101b6049905f05e6090400a87f1028a01b40ef819d1af63c5a0cec1df10b60bcc120808500ba1ccc9508f7301fe00c403287490e96486c3dc872d23ee0bec92892e50c5a1b8c1c5819d0256147435c874506dd01b600a905f01261fc4179824100da125497283891e2e00bc03287490e96486c93082fb06ca36ac7b98d7f204a070404a449585e6021402e87bd24a64a0c94392fb00ca4ccc92884cd006a00bc237864d0bee3c6a036c01520be024c3f88de905e61ccc0369025092a48e47b9449585e60904042805d01fe00c40df80650ec21d243a5838b24361cb48fb82fb24a218b43718d7d092901b604482f30482021402e81eb25423dcc07f803100ca1d24407872d099a104c066830500da43742b084d921b537a61798241010a01741c492e50f7a494c9019283250e4bec6ca806526664944266803508de19342fb90469bcf090420783651e1e35fc437c86f1ed11fc617982411bce3ecc1c492e50f7a4a0c6ca80651f2e00bc3f84de785e6379c8fd836921551fc69018ee28e670b646be90428127417c00a80931fd21ccc0778eb88e673ae43f88732902b48dc90447f18fe20bcc40a81c120391fc61ff914b03da0ffc17989391aee2fa43f84939838608bc0c68f688e6724e439989391e1e07dc0448de903aa07848178dc31baa40cc81586a1054a40c26f4c1f706060bcc120805d03591cce7878dc706060bcc120808500ba06b406481fb056a1ccc3de92530c9a48ec97d8de91f7e13648988fc09bd304040a590bd1baf155485d4dc783aa07747c9493992720ffc8a54be983da0ffc18182f3048207740808761070e0f8c1b287b6927307b41818fab05e6090402e81dd1e1e06b60428089019a13349464093a0be0bcc1208015012603bc07480f31d2e3b0c74f8e7d10b60e240e087611bae000c3aa80948127024c7f4414980ba05243bf91f105f5024e82f8241002a06b449c876717d2024c7614be985e620566bb829f207d1fc614f8f968ecf0244179824103821f0474f9025008a0e2497287bd24761eac3b38f93102a062414f813b200e0d2c3f8493985e609046c08be91d860e24437893925ca3a1474787bd1bd235fa5f4d0ab05e609041c482b325ca03ec3de92870736371c5f44d8181220bcc12081c30f163b0c6c0838925ca1ef43df923b0fde1d9c3dd8e8f03d620460c3822e8f1742ac179824107124b943de87bf250e1fbc1cd914b0f763da21cdc5b505f506b682f82f30482021402e88110736216c6f78ec31d3e0e2449c878b25ca3a3c10c87bf24a617fc91492fb035a16542e591611d9d37be787905f10b642ac02182f30482021402e8389056624e497280fb01fe1ef4929928725f63eac7b4818900fa0bec1b28165091a15846f8439b9022417c179824107363b0c1c482b312724b9407f8e8f0f7e3a140f581870fde1eec1174de9a50e371a1cdcde90736417a6f5d0ab04820acc07f8f689023005482f82f30482021402e88111bd6216c6f78ec31cfa0e2404492e50f7a494c91d92fb0ece133474780cd03f23b3c26c86951da137be787885b05e60904042805d056a494c97d90ab01121334066824105e60ad43de9287008602849018def097a2c5e179903f2166010458b4def9bde07e46f8d0bd09a242e26f7c5e305f537b61918dac9bd7204482f82f30482021402e8de91d8639f41c481df01124b943de925324764bec3b384cd05963a3a6f4d05f05e60904042805d002a37a478b838903be4b943de925324764bec3b384cd1dc607ac0c5914b019a227420183a09bd30bcc1208dad056a1ef491d8323229642ac3b38faa9bcf077c0ee8fb29023417c00a839b1d720bcc1208de71022)) (q (ReplayFast.packedGroup 6 0x38de175823d056938d60f8810b02d138ce275846a9c13139470446ff8dd21bfa718c0e9014538be8be87f89c5b0f5419f839c9c57441c38e4e07845617047034e298a32159c29e4e27a56238963058e23907a223a710c3230821387e134835a9c3b1c9c38a4e1b8b82152270cc52d0b65050e08281b4827f050c00c813e9c2b112c3214e138a921b243214e118a4e4742707c30907d5383629385489c1719fc3214e09884a119a703c6290c4610446ea840a9c0b1bf435e86449c071b2c3244e018e4a1bfa6ffc5cd0c1537f62de85270a9537ee19c91628b47175c2d14df98a4e153a1c8c3b9072137de13a83629beb1bbc1bf4df3889a37c6292854c9bdf11342a84ded84de0d8a6f5c7290c3d37a61968de7877e0dba6efc5250a9537661d587149baf0cdc1af4dc788a619226dcc7e522fa47726d8c6ef02b20dfa6d5c6ef02b215926ccc44d0c85365631a802a9b2717342cf4d8f80f6125a6c6c51b1b17468c4204d818d6e0e4a6bec44b099535ee18483e89aef215442b882510ee14f435886f698c331841a94d558c6a18cc0154c618d661bda5f4c6a70c1d2f6629385b0962f0ea438a4967a5a60fda49cc125039d2226137835a90f30ecc1fb486f8fc21e4a433c32f07250b0e12482c290b70c8c20447fb810602043f8c20f03991fbe43b86f68fd7146c2d047c586120e5c95447c1810e135c40747bf8112039c06647bb8b7e16da3d6c04f014112b625684af083e08da3bdc7ad03ba1dea3d6c7ad1f0e07947fc47ad83c6077c0f38f8c8f1703d45ec4015802a3fe23bdc1e103be3eda362c6c51d5e0bf475a4761a46e1d523aec1c501291cd601d872e8d8b0bc41778ec68d333fd47b981c31e2d1a262dd85c3036e0064050465f80860282313c5ef0a5a16c2310c1f1021606d22f1c5ab0e99100e313870f0c410e6e088833903690e0e29685bb0bd216c20fec10503d206d205bc41d0ac21a22036c0d70076025a00ac1b523ce044c2d84007a0fe01b400a80b703fa036406e80d1203a42e4003816b1b1a3c3c20192a105b644ac11941fd83fa01b41cd83831d7201b40b580b7019e1b121cdc1fd0ec202da0fec77b03fa0e6c74b41fd802a01b482f81fd0ef50e2e6f6914a83fb05ac0fe8eb8816f0e2c05b85e300d906b608181ac8bc736e480e45b5804e041c084846d081f196c32f86ce87173fa400a80f3016e417c036816b0716103c444801500da417c05b838b081e178c0e981eb03de42ac179824100ba02141c485b5217a1a647d545e381e6178a207c2f304820ffc20745e382d608ba207c40f2155100e20180f32542012c16c80a11b9e1714202438b81e605ac2f181eb07160f3e1ff822e8717178c0f580f3000e05ac855822f04820f3c1c5469982021a622f1c7351f550f3e12082f307124b943df87ef03be0fbc1e783650bc607ac0b0801918c11cd60b78f688a3b031c11740b78a3a02dc75c46e385b61c520d6c56102c502de82f806d002a02dc7f4816b01de06b4362c04523e906b614f82f3035a05ac077896687073da46cc901c816f3fa400a806d20be05ac05b829f07060bcc787901d207e07046bb438381de011403e829f0f1602846e785c50892130a05bcfe9053e03bc17986c5060602dc0d6c7c1070502de36282f30482017404282b524a640740ea80b7035a4bec0fb81fb0eba3efa362c7c51bd5147682f82f3048201b40b5801501e61cd4362839b1d2e1474371822e8eff0c0c19446e385e6090402e808503a607b40f581ef1d863a3c767838902020da434cc7690d311b1675c8fe902d603cc3bf822f046607b437180430d8a02823bfc3ff1bda1b8a39ac01501e6417c179824100ba01b40b5877b07363a5c7668735045e14761ff8ec3081f0e243f587ba8737417c179806d02d6005414f839b1bc63f4c28e8d551ddd0e6e00a806d02d607f482f43839e1e35dc81f41fd853e03cc0fe83830efe103a1c1c2f304820e241c192e507de1ef48a592870735103e1798f171aaa410a1c1cde70b6a103a0fec0f3070607f428e477b9d723fa400a806d20be05ac079877b0dc61dfe1ff88888ef737b48a58d8e8e6b074c0f681ef1d861cd476747678852109c367473589a21752326c08505ea48422eac08505ea0e246d8451d81de011403e829f0f164a841918dcf04660284895844904b3170c261406d80da41fa056c2590f5a1dfa036cfe900da02b40688f0f00da02b406c80af20be005428e85d5203a0c0c1ff81ed2542362c16d82d9207e1d24019886700d5175628e806d015a036482f80af203a090415a87bd250e0bec1b28d7f0b6a42aa28ec06d015a005428e80d9203a037485c805f03da0ffc1818089019e08bc11a861b0c3a065435c84ff014a0b6c3b3451d80da02b406e80a9015e417c85c8f6901fe00c428e90aa880b101420187148a3b090402e838925ca1ef494192870e6a01ac928841308de19340b2c4df08cd02b60568fe882930da40a440ad80da417c00a81650a3a02b475c877b019e0e0e1ff81ed031a08ba159c5250a9102b628e8eb9048202bc05681f7020606241c18160815b02bc15980ad203a03842ea90b88f170b6c6d645d5811237541208fab217a04042ea923b1bae052a3b3ce4d0e29147628e8eb90ece1dee78780d320391d9e1ff914b03da0ffc0678f0f12722fa47d5451d8a3a) (q (ReplayFast.packedGroup 6 0x3caa460c5190ada14f23b9c53d07db0d4c1e3c7d710550dce29385b685c7022404682e4802b0dcc06180c1002a0b8c1f6801f018205a475883c711ad1a662e3859c878f022404583c71fce35fc74f437385c6005449e801f018205a406183e306e61a6446b8335011e022c3b987e9071e068c4ce852d0f7625f23b9c08b11221dcc4ce88b383463f9a3b9c08f011614b42dc89b70b8e467a34cc0c5018202e43d9870f0e4a3aac2fc82350d3223540d1899a8d33022c7fb8ff91f96180c4d24373803e03040b480b9124e1ecc38787251d5608d41b9891c85c724f415c8015127a0b8c393869885c7030400f8169002a1ecc47a83ad011202341714699924e0f244db42b98d3224ac1dc8914802b24f400a87731249005600a82b911821c4c044808d05c622ca460c2b9002a030406183ed11810b8e19182e291830f1c389870f1afe102a1e3c08901163a5a15cc015127a0ae41e38914917709a417243c78e26022404688e105c60b9418a825707ea1fdc3e892af04d223e215cc0150e2624f40a28089011a0cd436c82b911820dbc3ee87f907ea0c5417188b28573030406183e3127a007c0b480b9011e02241e382b9070608d474f808b1fcd2256467891685730ae444a43c78db20cd40a28eda86e7022c45d89151242068c1078fca802b030400f81691d5624f4061801506e6232c44a83ed078d231636c8ee2878f030400f81691d5624746ef8161078e022446288cf04562604477cf7503863c62467cead1e82070c77b48c58112022c7fb8f331dda26040e2822b1f95225649e88cb123a1b6419a81450186030404483e312a60ed4761836f1d5a0e3c3f187da86e7030400f8169002a377c49e80c3011623141f18373117624540d1892b07723f9a1b9c01f018205840b588cf06e61a661da8ef886e7051446a81a30db20cd4047808900fe02340458699071e3ccc7ee8eed0fca1f9c01b81c50fba20ec7618fcb06e6253c44a914b05e6146c2c08e950b3a2594068806709aa176c8f048cf8db20cd40a28eb511820ed477148c58182007c0b480151bbe24f40b0814501862314394822b0c52188c2e383ed119e25cc0d188ef136925ce36c833511b60f248de891ba3022232477c0890116068c477898b0792245e7578fca91df068c28d85810b3a21143f492a312e6140c4bf48cf9176246c0d189b50b023b2448b48c58182007c0b480151bbe24f40a28089011623144678ecd1d09233e00f8145018205a46ef88c5119e260c1d5836304d223ba467c6d9066a068c0a28e8f003e03040b48ddf07923ad42be898a918b22ec46788c50afa3c041d98ec69e031b6419a8ee2936b022404589b51e6d260e04588cf1306241c0d181251e613b8e1b786f70e8a21fa76dc1a31d1f0e3c8c087e4936b3f3c0e28ef0802b030406183ed003e030408b81691d5624f40a28015136a247415c83ab120a0f1c44249b5802a24f44da88bb0346007c0608161031235fc49e816b02d2005c01088e1075e3b6a4dac0151afe24f40a289b51d1e068c771808b1fce3be61e489649dc7030400f816902c235fc49e8015031205ac00b802107563b6e1a481410a4a023c0d380c50046022c7638edb1d2611bc24086571fdd26d608b89b511820eac45a88850792236a4dac3b5110a22d41d788b2802b005404781a70e290ae66bf891d136a232a00ac015057126d67478952857335fc49288d51d1e257439489a4802b007c06081611afe045c0b48eab127a0ae409b80151176246c48e81a30a3615f429e8823230626d476ec5cd0b3900562ff8eab0112022c00a8981078e232c7fb902703823c62755c08f0116246629685b6802b00543b9c3c91369005600a81a3118a15f476340158bfe023c0d380c50182022c7fb8fcb0c061dcc00a42b98bfe023c0d3801f018224f40b480c5002e022c0a085250b6e0ae447c8905116a068c48987730792173400a42b98182007c0b48017028214942a48161031235fc08b893d02d60514763858705710f1e1e489a0857302240468919110a0ed41e38edb07123c0c75582b920253b6e044808b1f923bac74980d31d9f00bc03392ef109d246648b84491231221636c833506a622141b74981930215f44cb4ecd923615f44904ec98a062462763c08d01163fb48408389215d3b0e36c8335076a466a710c3ad1c413ae638984109d6b02240458e849d631b9c8c74eaf9e6607147764ead837e070476d4ea783863bea49ac5cd12693a5e7f38f0d03863d92747c0891d2e3a3c74fcf0d0382406a74bc08b1fce3a3e1da83bf12913a167b68fed03863c4273ec1590a4a15242b284eb0c5939ee41f88550c1539e604282eb254939de07b85108c5b10743164e758202391a739c5bf1c3139c604384d5101d39be0bb814e9cdb03a416780a29cd71b6c38f4e6981e607b40664e6781e639960f780cc9cc713b42354e6189be143a72fc04700f9221e44388729cbb1d0443d4e5b92ce440272cd2c30b39395e2c888210ea539562cc84a29ca71c9438a41a983ba04040d44d9b807e366a728c08d06120332727c5390b1d1dbe23c85390ede019a726c39507c91dbe3b7812a9c9704448e94e498e621d2a723c05b245d391607e81c31c8707740d4930b0295390612092e49c7f08f49724e3d8c6e38ee37686ce9c7302fc05e86948f1f0bac18d878f25c9) (ReplayFast.packedGroup 6 0xdb2282c5050199473636991cca4ff14bc015527ba5ea1bda8e6c121239949de36f83bf0e3d49d621684aea30f461c3f55273a3ba46e4962527189d20c2c1648029095d49b63348f9d23e347c4446526b8cd23a52934c44b23d1499e33786f2a4cb112c4a9525b885e190a8eac6870cd2475292cc1f124af042c0db5255877e2d92928d1791731493637b917b90ea1f44412917aa49710bc324524981ea144a923d2bb0df1490e35483f4a4831cfc8c8523f8cfe47a2806c6712019476619191d89f3b1b6c7ce4cb18d0e32c291ec6871a6148d60928121139946662bf9198a46315c42c38cc49f2f3e5c43a522f80560d1c916c5310d9d48ae3ff83f4a44f358c2e68d5aa4470fec96986f4a43f460c4295217823e473286ed0dd032d145630785150df1219e4339193255d485630786ab07f5484e44386f69c4f17442b383b9041e389a908c32305cd4836281861ea41319d43224fab9f5644028ffc82b0fae46428fdc45723e709dc32451f190ee4b12735c6871cd547be0f480cca3db048409289c4a3d709ac32451e984d6192a565c57b0afa2b2a8f2c57b0afa33aa8efc26b0c89476613582e6a3af45fc1ab51d3841e072a8dac6810c95093e12783070591468e0828140a33715ec2be856719ad46662bd8567143d463e2b88a36a31707a411a5181864a0b9a8bdd1a90a7945962bd857d1735457e2be857f13d9362606e8d88a2a3034c6e2464d83be19322eac1df0ba921a606e886890db0364436501981a640627f1c6db1fc53c0620a8f00a29f14b46d542b781b20ada2dac4ed0b6935d61758d748ab31b5c2ac4dc38112370a810c0ff2041452601c80969db7078476d513781ae0252734c3031cd1390e0808e428b47147c2d14daf85ea36ba83dc4cf20f53b360fa8ecca26707d481f507181d241c2815c03720553b1e0f58ec6a2630efc8cf478b83de1e2a427c0d1109d378e0418705010e45ac6f150e9867243a22d5c1f50b5522ee1d788baa24f1c943d945e383ea178a160c30705814476041808510cd4416277830b01991d0e3a19104a237020c04385170a4e16844ca510b8ce21bf2884c33f06f9230609088c0a2071a0c8a050e9874e0e7272ece5d0de5439e19c83a7073d43760b38dcb0331436e07580a4a1af01440a045598ad614642ac48ef91de3fda818c12513be16044f64ea7a0623a9c7e74d6d8b82152a370c6e10dae1b746b650d38dde1bb423450bf99da1a1c67350bd8ab6442a2d5c1130b55370e0728dc2a17308ec17c827c8cbf039432f50b3808a040c0c4813ca157149c2d950a383ea050a84dc0d709a61cba210c6cf0842424e31c802aa10b1b4c884871ca0ff10746d4507b882a128a77cc6551df11d8e127876290db07740b9881510d920460f580e7102141ce020847308693b3627385ad0bf1380e1d78e028d270074766833702751a4634880cb0d2541c6167906f809e027a835c56d0ae615e469650578092124c03e5053846226d411750478b8a153a29dc51b0a75410e8da871ca03300dc80c503f8b5a06da819c1d701be391a73cd2e5260e39e2818c1c5037e3bc2817c4b1223237f422d4d859b0a1e82815c1c501a60252812c6ef0709408601b81c3025540763b8878ca03307146e24dbf806e034c6df50158d92153a806c6310c85397672e86aea00f177c7fcc7f30f013fd611d827c9fc71a1c3284fdf8d0e0efc7354fdd8dae1bda7ebc6c90c913f4e97780969f9b0bcc9284e7d8dde39f27e5c3f107cd3f0644392c49f7f00e43974fbb875a0b9a7dbc17503ae08727d9c6d924de464247cc8f923b93eae43a87d123213e963a186f29f3f18c432245238106148a7cec6870e393e5e3e883569b7f07146df4f938d6e1acc2ab46e389821b8a6d9c5251b653e36369871c9f130ee48de4e7583ba39d26dfc0951b7e04aa7c3c73f23b93dce21a8f598f8e1d2a4b9c6e912e5369e1968da69ea71f1c2194f438d061c027a0cebb02ea3a3279ac16d1d193cce799817302f23cb2799cf3f02de3e42795c173204138ae71588529e531c84790c883111d3c7e1df919f1e3b0fd478dc7ff11213c663e883529e2f45f442b4e0384ea380c1ad4f0f8d921b3412a4f0d867e3c261d4839e9b1313ec6c4881c9e0b010c072807c9e070074011802921fe1532780c4cf094610cc409c80710253be627684669def107c2544ee381fe070c0d545ab8b56474a76dc599035d3b5e0ee810102a13b36297842d0d9d3b2605c841f00a600aa763c18702c53ad62d6916c8c4f16fc252862689b7077408081bf02da136a757c9670df13ab607a86229d573aac3f34e2d874a38b2755c83b0b393a7e2ce81cda316073274bc707074a1c5274ac6d50de53a3e29289b78dde1b3a4dac72922bd269637785648ee71ac43598772933b07b4728499b8da61bca4a9c63112a5260e19e813106c1114601590ff0a9604bc1174441888211440154981877e0fda4bfc04f014d25f637289738e4e1bf24b2c96511e522ee044808d11752596044808d064609a417049538ce6190a4a7c6830df924ae1158192924f08ac20849258a0618a2490c07b032d247679f8f3103823b6248bc4490a2524561a988f98fae21fc37b48f5865a04741a948e18b82377a46bc3c907cd235643a87d1255d233e28d853c86e7023c04585bd06e5232e7948ed70382)))) (q (q (ReplayFast.packedGroup 6 0xb1e12482c6987b07c40858160987730ec61e858118a930ee2be8c3aa06b180c38d8601206900360a5800d101d4f9607e814aa7c70c241645355a6aa069a9b2c38106fa07dc0b14bf5a6ca161c5fa473f8e7e0d429d1c0bb2745165e3f1886b0b2e0e3a9f0c4eb08cd37a636f8de8a7bf0ee41fb53dd866e26da9edc4a709852206440837aa5eb42bc864871b219940ce9c085b69f9704048194bfba06e3f2c8544bf7810e135c97a4bf597ea2fdc2be8bfaa78b1bb487186ce986f4f1461b53d987722f4a9ebc0fd03ae391a9adc41d067917d69ad85f49877161c61d50c58702043e08786cea15b42b486253918dde48b219ec33b067a00aa871c34121c5360e0278d82a6e307e40cb50e3868600aa286c4e10a19423e8478a1d0b163322847c5850afa2882800d08f21c60e2480050438da6410a61bcc3707922fc269ec5d11a7948c69b89231272234b2856d0c70e3642b29eac44127971bbc29883430d9d4f2628f85d7235d4dbe9e593c926dd4f4e6d5852f08cd4f460ac837aa79f3aec6db8f10a79b1b341be536da6da30329e5ccef1a7215ec6b353c98b0215f467253c3a4ee4f0c38f53c7a15e42541f8901ea70b0ed45055199a3324e125f3cc2f07922f9a9e2c3bf27870ee45f053c1820e042436753bf86860df29dec1ef0bf54ee646a92c4a3e30ee47354d478daa351a1ecd1f11f190f5e1eb83d8a76b056449053b3a77215ac2c28a468adb4ed49d985830ada335a9ddc5c70a06100a51bc5810b1a28da9dccd1b0af228fa9dbd3b70b0215ac66a53b7999615d468d4c9398f215d46494d179a2e16042b58cd09a2f345c2ba8cc6869b0d342a046658dd619929dacd1d148215dc66653b3944a15a452453b18e4a1bfa1f5c0bd01760faa9d7c41d08d14eb62e3913084cf099c1ad53ab877e0fd24a7c725129d4ea678d871ea74f0efc6369276a74b4a4440d51cf8dca1c948e74e598dba175c28f8e590e394e8e05f85fc8a0f141c27f80cc8e8f171c3a350939b9a2cc231bc6eb0d9e18dc849534187664d029d0cb811b9a2dfa909c6d324254e7e37791c4a73b4b6c27d539ba306468273cc2eb1cf146de36c91b6948b16142b58a44a7134e243e753998eca20142ef53978dba147c2eb8e590e4119de33b86fa9c4b38943904e2b9c56182a9cac50507ed38be8ce85059c5e0d4a27ec4fd0a094e4e2e4860a87db04841f65385a70a33142b98a1ca70f4e1c669856d14414e462c48ccca71f19f437d538d8d0209bc323538b8a5e1b3a9c4d1830b394e1e2b4858314894e162b78589146d4e0e2e88f9ca2c711043214e0fa2c6383c1cf538189ce12aa9bfc52d267d4c0e2c29302a6fb1cb44018434a3971b648e5853aa2ef45dc37b502582b240929bdc01b0052116a71dc6311c753b7628d8edca6f309c43255377888a19229b8d37124614dd62be85810b0a28829b9c6df0e3d4dc62bf858319c54dbe6978587199d4db660f857b17f54dae19686d906d94d9e6bf9122a2cb45945cd8bc50af62eca8b2d36722ca161c5c85367972a16045d65365981216045fb523194b628942bd8a40a3374d9c8cd923126c94da61a2839ca6cf4dac9b49366a6d73464696857519914da62b5858119a54d9e67185691a854d9668e856f1999308e36986d90daa308a9b1c63504c219229b0c66f17314d7e3378b94a6bb0e7c1d0808d06894d6e2c585710b0e287a2fac5f50af2163466945f5944215d45224347817e17d21a2c345068e00aa94ed29d09914d661388646a6af04ac8fc8218a6a30cac9a6534f883e12aa9a6c6d312294d2e38383450c6a1b3a9a4c6b10b411f3602d87cc910715bc44151a9a35216729a3c5d10ae23c847c653458dda0a2c9a1c6310cea19929a0c59d03360e7a78ecf1d0e3d44261ea9108a67f199499ec4ed08c94cee93b83bf1e394ce62e8857121094cd62268952a5e70f5471686ef25e525f633c897ca66319e489f44218e0e00ac1a28420a65b38b41ea92f29c1b16f470651c98ba24722897c41f225d4cae8dc8356a64f083c3055325962a23d44eb53238412072a990c5710b0e335298fc11d040e490298ec6ed0c721b3a98dc5d70b9a350a98bc07d055d488e1079222a62b18d413086449a1f1b4c36a8d0ea6231bac367530f8dda1082986c20f13014c268bb899a9b4f0efc6d3530783fe100a8dbc32d10d646da96ec28b25b94c0e090924ca603083c92052ff823e27ba97ec5d10e3947fe33685750dee21ec41c86509b2b192c32284571b2946ce1d991b29c5347fc71452f98242270297ac0fd20654ae695c9100a5e71d8c88452f1812207423c3c82b0f0e0602976c22b0c454bae1968350a5bf0e9419f83d5073d4b763769108a5b315f496bc12524994b4618a82dea59715f4926c773249949061df9240a59314d40d985b2a5870494960d1a90a8138f6383833f1c79495692a8bcca57f109427284aa98db31b444852bd84d60b7a574c56b15d14aee2b58d40a5730cb495d4b178e0e2c5a95bc4dd0a254ad605f84aea4230eb49084f979f2e1bda955c69f07e94aa63ca81d0a37346e437c529f8e3a1a74304529d895e1374265529b81920faa94cc6b10e411fbe10789c88fcb1f9436987ee9c3b0eb470e5297820a04ea94ac4f70c1d4a3e2c385751a814a2e1df8e5aa513153c08b91d2a50f07cc1f452818766) (q (ReplayFast.packedGroup 6 0xcc03347c18f461f2a10fc0d30f82228410f8d859e8205fc0b98fac850b0a140bf81731f4d0a1674581751d65087e069828507de17fc10f879f24c202624e8c101029522860ff87290b8218a4a2e8622850b5264450846f13a21ca42e08e970b821ca4a4c88a101a61f040ff86230a8a0fbc2ff8dd90756517485184e100a60704142809103fe065c09d81071d26521c0138dcb08de12046c286571f1d361601780d31b0a3eda6ecc5c10e52034c3e081c1050a1c526e5ce891d3205cc7c549f589ba143a4e8c8e120fd0a1698c82849197121483f48a1a932170439481ff1196188c02981c101a61f041f785ff1d2e428c1428dd913a2121445049d1838205ac09d81031d1250ea450c9d10e52170406987c1038207fc46586231d2e428c1428dd9293207141f785ff0a6e5274a4d874f0f461fb410e81d303b2075ca42858f0aa63f9c2e087290c46428c27085451142065c6e5837506f20f6c2fe8ee10d9e141c21648a19142286c4fe89df0a0e22141ed89f4a93b1ca42e080d30f8207040ff88cb0c463a5c8518e9293a31ca42e080d30f8207040ff88cb0c463a5c85182851bb226d41f785ff0a6e274485181c1012207fca43816b01a6164c3f6874f1d26526e017806693a3014c0e0813b020650ec4e88e8982fe05d4744543b81a63a647c5802f03ae05cca1d821c919735b40ff80d30f82066447081c50382024439483ef0b8217fc29586230bc639fc79b802f02fe019c3a787a31f6e087446581d302c54d3e26e934ea93307fca4bc72911813fc619a838e9dd307d40da4ee1818a0dcc2fe47c183fe1ca42e087c101e218a2703c08501063ba23c7c23d0f1d1f060ff87290b82525c31187c10116381c1d286212146064a3e0c5c10e5207fca4b816b0f8218a47f88ddf031244b477085c10e5207fca4b816b07de17fca4c81d5043a1e7c93081c1013152660ff87290b82525c7f88ddf031205ac3e08f84a25b12f432f4ff18b821ca40ff86290c4613842488ff08f8307fc0eb83ef0bfe08743d0879d24761f027f8c50f088636a23e0c5c10e52525c0a286290326151431184e1092252642088407075a0e940fd88f3214644b46e982e90f823fa6258850e8f83016c2db85fd0aa6052c0808fe90f823fc2a4cc4e109220c8c190850f088623cc06685ed1b51525e1408628a92b202c3af4af78dd23d0a55dcaf7138e084c55d4da581c23692a49c6310ce219129f3c10b27cd5246272842508d932bea488caf143208245605491a9222bf41038a5ca923084c10789cca91f10b42db85b30c8e482620f938086e318c4904405d80b601741b8548d9e0a0a9aa45c68b0ba61c72a44c3a507ae43a492e8408a90f3c4480f9485838a07047b690a31fd9520e0ac8196a9031c9437d547f8dce1c02a3ec6a91e3d51ee137947906b61c4470254798d961912a3bc3a706c110b636485b30b6e10b49c054758d9a1b042b254738bbe06ac90c884891af1a1c33488d684430884a38c3dd080d51be1d58092a8db09bc049546b92fa19fc4b990fb055151a639286fca8cf16647ea491b8dbe246c8cf5465846208bc2e184048e7310540208738a41707b4905526380b2498aa31c6590c59518601880ff037e03640d593f500cd517e0f2855527c944b607881fb22590c1e04683070199517624280b6a8b703fc0ea81aaa8b3180c0ed82b6a8af042c899476f80621dbaa2ac5390865514e07584dd096a028400e84a8a88b51143fb50ab8b7a42aaa28c0db00d1513e4038434a89b46548ee544ba262512678d93dea88f0ed4a204faf90fa20f4795c6ab0c1d3af67d78f2b1d7951163f19440a5d3068c9745443824a4642a20c32f071d50fe28c8556a87b036410b943ba50a019aa1cc5bd0b6139267248068a86f02841735435889a383285cc3af235906f611d81bd217147661d691d8a867170c906543182da50c26e1c1fb1b85452606a91489e6b16ec79a4ec782063b1a6b8c1711ae1361e0758d868ed3016c3b44e078e52381a818c11f2061442e372910aa863075c9f2542f88ea00d40334e75810639d2a16c047234923062e0862887db230419783eca857081c8c65429823a4772a13c04500f9387e1d78e1ea84b190c98a8440a84704948ee5421875e1c52a0fd1c1283b45fc8ee496792ce1bd2a0dc32f2833047448a518d8a36047c29e918d2381505e1828e668a0b14149ef541580f64d660ac819488bf0d0c1a0863108be11049ac90e2a8273db475d816f1f59221e443899a863f0b9c172831f059150462e6919ea81f022404784c8a81b022c04785b6a81738240b284c2a8130574a03d3e10ac950160ae8380a723438c9c8415382a60e02a01c289250d50060ac8dab0d9a37d29ffc4530c854ff63c6923b1dad4cfe376828b267d028e07280a2a7f71b2c35e837ea7f318d4130828704a94fde1c0837f05120fa29fad2190e954e2e2e3862293e30ee44f8536d83f60fa25facbf526d94c6e31a82650c8934f698d8d3d1aa5351e19f939e99e71bbc9c546e18dc2351a649c58b19e531ee649856b0b0231ea79ac5e91c313cce7998e9d1e6a3a0a9f9c5e90c454fc622385290a9d4fbe3598720a45b1bac91653eb8e0a4faa9f6c3b9071d4fae87189b6a6ff0ed45b442ff8d7e4dfa162c2ff058926de29689b6a7d3199423253e783e2058a89bc03b226d) (ReplayFast.packedGroup 6 0x27a651e811f024a27a251eca3d023a2eba052c0e7014912be26585bf095e131274bc7291d2d551e06f83f10f1f0e243c74f599eb210da254c4dd0951551626a86030bbd47e60bd8da523f2366aaa1c0ff0edd395626a8e54aa831584853553f8172030411a553d850e4e7a93fc10924fd54ee2f584df08054c4e32186332539198687181590a4a36ac533939f03f61984331828f2626002aa4ed49d123154e66aa82750c9154de0828f2caa6b039ca99c04b01414f163b38468a6ab0cf49aa86cea38b1bac14591c527a205646a386cd0d8e1b2c2b28da109d607ec23180cd278a0c0c0389527054d38ae2e68e2aa43f182c90f859a9cf7173473d859caa6334f46b346479aaa191aa12c3d525be042c1bf5379a84a4c546aa844126f14656975919524ed54be1d7833d06c154b638784ca86bf0cdc099835eaa570cdc6d85529840e3abaa50c7110e265282a93c051008e0652a92c337273d34fea9286d30daa356436c8c1b0516268436b8d3f0c6219d4231952721c609c415580490c8d549e36986d71a7e1b546ac846119ba1b6460d939f14aa163486555258da61b546ac86d71a7e19bc2308cdc81270ebc1348092aa47009c00e813aa827047c0908a7ca0d741ac56e811d175541ae08f812114f515fe835857f0b0a162c68c518fa59a27aa732c08f09ce39922bfd06b0afe350a68ec503046d15fe835857f1a393cb60f481b69d1b07a4a434a2d945a296c520856714912916a098a451e5a05f47464a4582ee05c47414a2d945a291451d4a2d8afa463a514ca29145a15f45195521874a06d2a8fc1e9046154763348bc89d3b03dc89a4d859b0a3a72a8dc32d28315466292943aa08f04948df8542869f1ad431584531b8e0d3c82352a78e0e4a9c1f4551788923ab2a8ac6bd1b31544e8ca919eaa231c3c261924f0991543e36586bd06f954361358370aa1713440f3880ea25f12dc89754e3820a06da4f8c9f113f20efc1e489fa837b0da40de51ad875646b2a3bc33928ed179630285e4892b00d423a94e2847708ec019849529c509fe182827e885310a43245231883a48c2738c1db1ce14a4e07b9292aa130c3c3309507852211b41b285531dad198e32e86630d9d541694884a2aa071d4c40b885eaa03122c6d454ff899e13ea949c305252553f606c817f00cd53ee17b82b4a9f3203c9a954f78f0253d640b84faa9e7037493154f183ee05a2a77c4cf1033105424f410f821a043a006c81d103248ec00654ed810a0bd492254eb8ece445aa74c425222d539e0fc8162a9cb00cca71c0dd00d110ae273842aa69f12c49a753758b5a45aa985c5611c6936e66dc944083533b5c98581a8a463121c77c508fa462423c9ba858d0b0e28eaa70c9c3138a15f44e54bed993a30e4654918d15812476450891c97bb2fb41df83b917b94e162ad855f04a127e64f89385143127c64f889f89d3b407c74e81771f21537e2be8b870afa049455c4b0b99362afc0928b8c94d348d45214a67a1c637d24e9c1570329273e0af89a4937326e44e78a690242299a4e7c11d023e2c2a4dcc9d3137204944e754dd91423cfaa6dc173029d53668ab8738a9af1de49298dae9d9f034476754d58096050297fc0530281439e0d890e68447088c20149f38446188a4e3c9c715c2048453f45a583ea16948f349f193e227ca91ad23525fe2a1225fc0eb097e14326c5c51b1b16166aa69c1110369509e0789426a7b30efc9ec54d1981e316c1da8c9ca99f083c8e054cd8a4a4c42a5fc4850c8526b6479826b06e252fc33489aca99709bc1b854c98a3215ac29e4ea78a36047c29e4e899d4e3a22a63c5c508a6503aa62c44d056537be2e08dee9d273a4c89854c386e6007c00b813ca97f26c406280230cce52fca3f846ca9830224046871105c93d0e3728f42a97f1b9433387009f53406c0b98fa88a0b0cbc28254bd8dd21c021d1c08d01160cfc1d1535d8b7616da80ac1c10431216e1d6885a8743023404583a9074137ee046808b074e37ea774c5c508a640546e347bb804e14cc3dd8ee90b6106ce1d481b3057a4da20d9c02b03664d728f9c45923e552ee17280e9014152e631a82651b8d4ea61dc93a927bd52de1dc944527bd4bbe977884ea96b07b46fa54b381fa0532121c23b04860d42a58c6d924de4baaa57c4b501d627d2a56c56109d617eaa55d261205540660ed9018a95333240928ac6a94f12f43d654a585220a9aa51c1e327c950be06e942ea943088c2f68622a4af0a940ca4e0fa4ae383a4b3c6d912cd4b465728121150546ce16f91b321d116a61da90fd07ea0ac4968442b885616a4257549f8f76527685185b0a9330af41d140a78096029aa43c0ed0461521608b8ddea87717142298548a7234e44015541789de505a9e6c33106a5086e302821aa6af016406d91cb85d61d9283fc5cd1f193f9e07e81d726ad204e2dd81b68bab105424f88130869028e02180a284230e2426b85d5186a08445034fb78a4a36aa7c7c57d23953d0647085c11bb3014c2a448a19e8222846ec4f73820a04242d94f41838a3762773c1c5037e3b9a659c6bf27992fb66598c3307922fb278dc035082a3dcc775c0d100d13b8626f846a9dbf0a2c1544ead8b8a1542749cf1b13013a2e756861e9d133b7c79b81c11e8d376677a81bf1dd522860e18fc886cf00e41b391488f97))) (q (ReplayFast.packedGroup 6 0x2f0c2be92688393499c5cc41b995022f340e4868717921bac5d1894f177a14b42df890b095e214c70c85b117961c5c38d819b094e3d0c3798875161e1f8c0dc890d0c621b3c8fd832b068a0e3c5bc490b83921a1c5e485c71215253e2798bc30b9a214a485d255129e2f2c36f956316c9214e0e48687179213cc5e184af17961b4c48544afa76207260e48eb117962e8c369925509e62f0c4868e1110e6441c83f871f161e2ef41d9852d0b7e189c70c85b1094e12bc5bc83c9229e2d92257c4af036507264f581c910aa214c883899b17962e8c71586db274d38ae3ca84f317860824715871d177a171c2df8e190336072c08b811f1b662ec24cdc85710ee48344cd41c989e62f0c4f582090c16183c2e385cd09e213dc5de8b99174616fc6e68bb1027e047c9558bcb0da6384443a8795104a0722955c7270cee55f27eed2c71fb949ae2798bc30b0e49a67588bcaa4cf1a045879269174549562e38bcd0da6253a928c6a507f53d0e93293609c23499c9358b9924ca2f224a7c4f3129e154c2f9925117323d0c5e584f3178615c47ee8873105a2e8c708943f17613d0e9288b9909e6253c2a985f31e86223441792549e872f342798bc327063d0c5e4525589e62f0ca1a8bb10ace50fa928c4f3129e2f0c5e6856f22f22f2c4418b8b24a2223c41e9327150149465c58553179a13cc5e193832562556c5e483b325ba4952441c4f3178613dc441888f27064e9a441c4f311062f0a8f4c20f1d25113e09a844f0a99253e5db8bcd09e62f0c1468bcb129e199c8f48bc90ce649428f4c4f317861a1c842857d176237cea8c8ba2929f0a345e58bcd09e62f0c486894f1792547434390850b0e15f42c58b99176227ac6f9844d025e04d46aa8642929f0a345e584f31786242e2309250851b1b9c33f870084ab0a3412a44f392162f2c8f48b9909e6253a8f4d1e91216449c5e551e992162f2c23784f328d219e48f444f392162f2c3738bb709e6242c5e586830e0513ce2a9890b179613cc3728e32a3d338cc27950f18d024de2485cbcd241a13cc2e38fc112162de41dc92ec92171c1c95584f30b8e0f643438bc91f821a145c5934524a9242634383e689e713cc5d1476b88961abe34091e889e713fc58786af04d613cc27cc6812a9d13ce587950d17921a9c34e8bcd0e4a2f2c3698729171617fc484890b173255dc27984f91762160493391d5210a21d443d83b3078649541dc83c1104a20fc41c8b7925f61dac19f92910fe63c240cd90f10bbe14ec3f58431093d43c68b9842f2ae51abe27f8bcd0e4a2f2c35792650a062f24348951d0d0e1a0487846afaaee1abc5d85577961e2fee13587419b8e1b24a1d46af89fe1c945e5936117322c3c5e686d30e522e2c2c0926710f61d04a868bc90d221a1c87786af0c3a0c545fd5573aa1a09ac5e486490c563f8a9e9c20727bd4ec634393a792fa2f2227fc4ff25db2e2c0dc92ab961e55cc4da4879885e254a27fcbcd09fe21e4333920d17961bf437486e516ca2f2434393a6a41b55dca8e487989fe2f349068bcb0da61bd443f87ff27be21e2906d10b09fe2f345e486870db64ea443ccb79161e2e8c2e18b1689ff13fc4f58207150113fe5e6890d2ae62e8c9d8920d17324aac5db95710c3e188c4f98bb109fe07fc1158507171621e45e493d30d0e4e9c5b248799716442c5e585812516266c5b2887f1b560a3c3ff86cd10f24092955d2ab25da2e2c92a8b652ae62e8c90693b10c3e188c0ff95812216259c5e555818aa63b829d8cba327622f2cabad36124ca54729d8c6670e054bb6ab992eca55755cc955957517154aae5e695730dba4ec45e5958110e6441c43f87ff161e4aac1dc8b1716f14aae5e692ab0e3d56065e686dd174655cc30f8503173215d4933534f9c1a4d3c5ec557f8b82187aabac1b92ae955f65e68bc90d221a1c7c141c9823e14f446785430a2e2ef421785b30996066c04881c8aaf71aac1fc5579979255dea868b0eaaeb26d458755738b862e8aab8cfb711c21494ab7d3671c351d0e08f8743299155b6130864683732a04383870503722de40d18bbcaad74b4c9ef52bd875a0c8c95e55638ce225ca9c3d56321f60e72987c125039546666af81a3160d3ea63438d689a3f3ea475b4d1989c6144a64ec7b124c24522440c88102c1292e64e8125158128de68f85851495287e50f8575146d287e50f85790b0a331250fca1d0ad6287a664d199270e332451d85771a314a36042928c86e7149c1b9870511c217a479a83831e82041420f934f10c2100c6bf8621067e4c3c70453678c3e4d9c31153118c624c421aac32f06a955a68058f9b02e63a92ab3d0510712416aab2c2a72ac70c3414855618346081c1da91c110de3fc2aafc3d5067e36c2435c33510d50d36412834d10d5525601d8433292a02520c1c05b00b2060aaaec58b234d136e48d888b11221f443f187ff23ba4f7c26d93ec91ab23548d3555b976e2e2c5bc955987724ac2193c3270821555e0eb8218aaab05ec6d2555382f6366aa30c17928c1519608e81211565476e0799464895f115c13b809d095e0ea40d882e523b60b9aaa8d1fb27d5553e225864aaa9b46f4aa5c88b238f1f8c41f91c6aa9306d40dd81f50b61206626b8818975f1d9c2324a3d8036009409e451d817a1472014c025005236549bd49c7938e) (q (ReplayFast.packedGroup 6 0x47447c924d185d324e55b8ab3157e29cc8e689be99231c4c38687111d16188c0f490529917322c968811f023a2eca645ca41139604944f64c49a6fe2df256bc11728292b3e08e8a6884a309448124a779f124b8483f4a3b862a0b82514c9b7077228369f793ec936f2c2c8ee8b8c934b35ec17047618ec2025a443c3b51fe1189e1dc83b5153117c62f88ae715662b7c4e183b9233917c608e8a69141e28ec2f7c20f27bd136e36593f685f3136c2f78af70bde26942f485c707520be41d783ad0c4e17c44438d0b08c2343c50689b7190e15f464549b78cce1bd44399107136e3e2465b4a0d988a15f462449b796de3e245d348879a16199c44389b7141a321c6228acf041e33ea4dbcc8b136e3122506c667110e4b6453b45f18c4e17bc4d285f10bd2171c1d484db05f214b4389940d075e0eb498d8ad7141a11745144ab18d960d0c8b14a2982b21bbc90593f72a4e51e2506ca0d1452342c2c28c92941b29dc6488d0f0dee21d443e87d1107a2ac46168a0d28522e0256bc70d12a638ec1a18440956326dc9938c48936f48348a78cb692332c146b292d91a6d17be4d285ef0752136c2968713281a26dc48c842515621b2caa884aa95633824296870d1c7526de2f886ef0e1a534c4db87670c624f8253bca9f156229dc56c8ad7065e1b4c8a78915188a049454f520d96de453c5d350c5824a34d270cc20f2751342e56b8c9199f22e940928c9099f7303c65bcd0b15b24b6467d488797022dbc5d38ba50772221a61ac713085a19223f2c7e520fd198e38686630709269626d852d07521c4c70c86211349303eab591a6980b50749874c01824a283a5f2c67f23bd2aa65568c5b25b231d2546c213040e2a92430c861154204844de4861824a047450044db85f20ebc1d483ad0e261c4454684db186a21849068b6f188a2a7c09293012482431462448618e221c4c4308aa917af499c0dc4aa998d249540dc93011551136e54683a9075a1c4c17c83af09b632dc31383c9190e2e045588be5024a171ca8991dc8c4f1dac1d487132a1a189c253846689b70ea41d782f90e262a345eb85530b2a0ed45f285c709b617a492a44db876a0cd426d913097cb14b470c85b10336188493c8565228a095c21284e522b61924243864497af0ebc0dc4bd5841e55ec3064a8d875e06e41d683a9075e0be4546871117aa2f5c54392d90f662f825eac3ad07520ebc17c8a8d0e222f546078a9925b21ecc6144bd5875a2fbc1d683a9075e0be45468bd5152a04946054bd58a0a083c54a4a8d8e261c449348c0517ca2ff45ae8a8d17aa300409285e90c4607fc28252698e261c4460e8861894e0e0c2f4861f0a062182933caa9024a315a92ac1b91aca2c146398c271a6e0cb41078125076a4e52906ccfb15b22e9c6278c05024a0cb41da83530f9e1f443f087f7288e0fdc0cd820f1e6a342a862c1ff27e534566bd824f06f5342604e813a99232e9456b8c4d192234248628d1485f314b438983a9298a383422384531bbe52749c0886085eb0be417a9050995b3d046ef462f8c5e32b457c820714b1482e377852d281a4fac8718a67085a500c1c048618a5a38643108860a3ff51347c451fd837e4f7a8d2d2d71535453e1dc9212a18b083c2825085a3a621bc83fc3b928813f367f8838d061247f47e65021821a53c280ad5490b6d3fa608881ba9e8734f46af43e38192032c062834521c60f8a7a0c12f026a00aa4e8c1d513a13ca62e095709dd716f49a741c984260722771c34328493ac60ea94609d2b075ca6d47bb8dba4bf2253c4a70f7538ae042935685ff1b2417f4d1988fe5392308c0f71a3112fe30884be9c230344a4d4e0b805e3baa703c303241537ce0b8945e9b4706fca2d46e18de21b825ecc5bd17b135c60408e0699a314947a04bcd8cfe51ea5e5c4ed0e0a45ac90281a6979303aca534bc38b821542349c6ef0d252ef607e8d70976f0d0c862431f875a0c7a5d8c6d723fd0bfe29982fe90d305fc4344a1f8b7e4f6a4dbc705136d1b8636986e08adb287c2b649258b8624925d1c34126392e666688cdd0ba2336a5c5d00727c92de607387ac96cb12146d14b0f9dc640748104a818a4a50e40db49eb80a246924e8c0d32029266e1808e66929f04ec09f80531c190c260ee89d085870c24161490d89ba3fa2200c08b03e244321fec3fd08021c52485c5c10e4a187a429c6bd0d961b0c9e247ef8b86140c22584c28c5f18bc1048213157918be3f78a1489e704dc6ef41c9a7be4b4caae41b9aaf213cc5e181b91716214c2798bc303722e2c0e48bcb0c5e2ec42be890b1d2a21f441e860f0daa1aac93d490b839248345e5462f83922f2c317951d266a4d82317c62f1be62eda317c1c917961b5c2798bc30ae21bcc43a879510fa20f454084f3178607245e5857103722e2c10793270c1e4e4c2e384f7177a42ac5d18b990a4e16f40cd84492511072658781c92a1a2f24348866b179a1a1c317867f21ed220e2e88f288c5f18bc1468bb68c5f18bc5d14853841e2a02317c4f31786159c5d8856f173211248e886c91c1506e62798bc303722edc42985710c5e2f2a429c4f3178606e45db8bcd0ba218bc5e58ba32aea421438bc69d261118be0dc8bb7179a13cc5e185d11106440c5cc44af8c5e4df20dcc1b924d62e642578bb11b9a2e8a257c1b909e6) (ReplayFast.packedGroup 6 0x3240f581ed03a6080404183851f6a23bc02d81010612514c16a82dd1792455c86c9087208a435411e8738870b0eb41d4828519221c44389861f0c4614740d480c903d607b41d782f902de074c1009475027e27c41b286ef070a4ca41db918f1efd0ede17c85530e363e0c7e381c301fa52cc793877928a60b5490c90ed21220e2476d4201a8ea3ffc7fb871b13e2400c37793290709074e38987110c4606a40f681ff027e074c7ff8ff71e6e1c6438d811d023e120c9d48b8283a71c4c3888623035207ac0f681d3027e154c1db81a320d63dd41dc8b850f6608021dbc4831eea3cbc1db8101186206bc1df93fc8907047408f8b70876f1bec7bf428582de17fc17c8553075e0ea41d687130e1a1c4414283b71922187c31181a903fe074c0f581ed28ea4514241811d19f604fc5f68f371eea3cbc7bf85e118ce1bee2cc916b1ef117861da81a31dae3fe42f0448394aa282c0d18ff713f23a3c6308a42876f0a140b782f90aa60ebc1d483ad0e261c442f691e7076e18a424186fb0ea229540d1886110da04fc5678f3690db149470d486185022f2474c8e891de2014c09d80fb02063e2c406c8510f0f1de4930884e8ea3081c08e8ca903463cdc09f85251c363344140813b0206372a37dc3b7203d120e3898711076e18a417c83a90bda479c142816f075e0eb461c8a0b18ce081c08e8fcf1e8e067c09f85251c36334488c8281179204ec8168ea11df6041c068802f090625244a28c4f0e5e0ba428344838e1a135c81b840f22410ede17c83a90bda479c2e3828502de0ebc1d687130e1a1c440ff851d0c2e414c1f480cf01da039c07983b7128a282c633811d0a7a067c24188e11ef63a1c4778ed91ec2316c01782ef1b161976267872e890705bc17c83a90e221c3438983ad075e0a142f6905301ce03cc1db8c670b8e07fc505811d0a7a067c067851d07d2185c2f5813f2a46149470d8cd10276459c07d81070df607443a887d50fae1e1443f8185030200bc32e9101090631d232ec5eb0aa62f8c0a886ef1d1e0e148ab865d0e9e119c23780688ea30eb41d485ed07d246441ab8be304ae1bbc1c2824f05c11bee08e87970f2645f48c183530d6e166c24c9147189d14f60e587970f2645f48c191a8876f17b428e83e90c2e07fc8f385eb076e32a450c81a3023a50740e543b783fe0edc567941f1a52411c21782371a090ede0ff85251c363344470813b022e459c08383b71fee068c47c8d5f09071b9ca408dd10d9d0ede47081170a4a386c19783b5283e306c377838528c61bec6af8d3f12290a160b782f90aa60ebc1d483ad0e261c3414285c70bda17ac8f38b8f1782244c4f78b7d1222081c8c681a3176a3f3c66888e10a3a185c829813b022e459c73383e91ffa033c07d956123823e2c7f28ff70f260bbc1db918324fa133c2cf428582de0be41d783a9075a1c4c38687111922188c0d481ff03d607b4a3a9145171e2f044f78b7d231a068c5da8ff71d1e31220b7c3af07520eb40b78a8514e229cc142912715050a16389871115e506a6745875082df0be41d783a9075a1c4c38687111a1605bc2e381a907660a1490987b315550a16389871102de0eb41d4870d075e0be468585c7040a453c14288e10f66257a142c7130e2205bc2f683ad07521c341d781a91b4208bc31483e90606030c1f286ef1af604fca9185251c3633448718bc90d9e18fc1704205875a2af20d4c3a905f205bc2f691e70bd6171c388870d0e260eb41d78d0b139617fc2418629040a149470d8cd111c20a0408b813b003e040c08381a923ba1f3c3eb87d1220e1f8443f87f7234e0a1455f86e7290237449e04285877244c483f93df1d8a21b47da41a98aa62a6c14290271f9e06a47ca4285850a3b140b98fb4850b0fc41df8285150e35e43778301070908162f691e70aa604fc10285611a1d081610283b9215d120e1d482f902de17b48f385c70e221c3438983ad075e342c4e5855303fe185c82980f3090604fc29e820527be0ee43fa90df213a441c35287228a7b2a8c55088611a1e146c29e81450f0d120e2f585251c36334447081170276459c083852503fe171c38687110abe1b3c6e886fb09062a6c555928b20861a1c5438663154d120e1978505269a2afa0b7c7110e1a1c4c1d683a9075e0be468589cb1922187c745862303fe414c0f581ed19f6154c09f8d0f02de081655b8ab328ca08120b7c4f1181e4f7c1dc850512be1fe47da8121290220340b786670916120c5624d0f953621847978f751e6e06a61df81a89a172bd4556832f1a1617ac6308ae70a4a386c66888e1022e04ec1a981070fae21fc68786cf1ba21bec5839101122a2a6436a8e3b16013746329862c9a1f1b4437386f7160d342e30f8e8b0c4608bc0f58c6115ce33ee29291231c35318691a8204939726f44e69127137e272c579cc0f229e285e0ff938a834b037c0d2495f95e6322c5728205155523e61fb87f70ff21f4443b8c6087972f04a1589ee840b46fc46741a5871e0e340d2823d1ba1080664988f9194e326c6458b2512be285c0d1851b1d4e4634411882b040208148c187e10f361f5c2d0859d288224e41aa84d507963efa47ccc930da623e4508889f141e27ec0d1851b024a14f4411882b220e460c3f0879b0fae16748879441238224e41aa85db079600e4069872e91f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c16b904316f60da60928c5885af410c55542cd87520da416682db05ae35c41c284d3078603fc2078fb51f423b9406b81c3117a1932207c3091c8639143bc88ef1e0e3bf492983c11c7d0f0e7fb8f8b1de20f0c1e080fd01ae391a1c2cfc71e4e391480143698d561a7485443119c0e0fa46bd82e9061a0c441b48ffd1fca1a94801436981fe0da47e1908b0f6e41da1b4c3691f4e1a947e3436981060774184877924a60da42698e4701c64164720907c86d34244720907883a702d400383a905f20ebc1d6912703a50c3e5be8aad024a316a0e9c71129420f94389862903fe187c2e391e703a60da454d8bd116d62c9461c832d0db20c3c909436986d22f8c5f086d320861a7c93d43699d262df463a8aad065a396c36c8915022e0e120e9c1ff03a60da41da8e5b1fee512c8cc436983a60da460d8a9903463fb21c2c12511c253421b4d14f07722a5c60c81a31fed074e0e98bf317e22a245ac86d324260cbc187c915022e04944708be683a73fb485781490792068c654402d87520eb4334950d17b9001e1d482f9016a52848f38fed000e425438880b50e2600b431181d3031605646bf819b02d60b6c74293ce83a70da400380b50e221c4c01689f31d16066c0e9816b0bfe0be42a983af0ef645ac187831d09be05ac2ff8553019a005c00f89ad0282495c8798f811f8a43ac2cc84d517150da600380b50e221c4c016862302d617fc17c855307520eb4207916b1c0e0c3e85390a1070a3e9a003c0b50e221c4c01689f30c463a2c0cd85ff05f20ea41d6830f081e0da426f916b133a0fa41868006881f05641f243699f5a154c0b581dd06121e043f9836921910e160f084ac861f02d43898711005a188c0b585ff05f2154c1d6830f28a60b5416e838503be103c228851d090642342568fa08a3b413c7cc84ad8b3213548038308890705ac2a9823d1b5e1ef491d83091f591146844904b1f7a08f4a6b8308881f154c0c590bb05de077c75d805901b643241dbc0830b3213549cc4385a1c2436484381e10b3213542ef884b100a48ec71583091d8a452c7da430f861e42ba1b4c59909aa177a187c0b50e221c4c0168623033605ac17c855307520eb478880d528020c3c1b48fad1afe4324742859902922a8a1b4c2ef1cea1354864430f85f245ac85d402d805a3c4405a81d30c2e407c0ea85eb0bda171c0b585ff05f20ebc1d483ad0112514c16a82dd05b62f24075836900860334174830f29aa064c0ac83e5278e0c6caa0430f85d207540b58553004e03ec0aa8193020e0a141f293c706363e9c02d830e8637037c18d87c104390da60cb819902aa5352187c08320fa40f4850909f1f4e08f4a6c83088293189c0a48ac0805b185c0e980b50bfe00b20ded17125fd00b60b58553005a06f2142c6ef243a299a016c3af02d6055480f81c103aa4544016803702823db20e9c0b502d60ea438888e11e5221b485186171792074c0c48fed203e3c440e093ce83a71c4479488e121463fb44368bc903a63c42100c0c307d1074e3888f290c2e05ac2ff8553037b3eb4184923b0f42274480f414987922a2205ac2f90aa60ebc1d483ad0e261c34388814919a22384436813b2a46009400f80fb0206041c08280b51f1606f41408bc903a63a64778880d1f9d06f602d886d19a2149430f86291ffa17b42f5851d08a21efc1f48e67019e03b47788ff71fca3a6417781e3005e19747fd8ef71b9a426c801840f08cd02d60a488e1075e334409d8107020621b417c87130e1a1c440de81d30c3e17ac05a862d0ca6533205ac3ad075e0be40a488e1037a14743888713050a334409d810303a6187c2f585ed0f7e0ea41f480252a46007c22880ed1cce041c29285ff016a0da4256830e816b033c2a98e39016a3c8c79286ad1e1502d610080b50d8a0e14427875f102e13ec23f868d21ed0e1686f82ef21490c3e85090ed0d4a4392100c385061e133c100438583be07747da42019f863b4c87781dd09ae08021b4c70d081e1a5a187c2011da63acc3568ed48403020c02c802f248a197491d8fc321be429476b83bf23c5074e88f8cfa837b2384668813b10da1c4c38687110c4618a42af91210c624f020a4c1d30ac205220b7d06b147204944f2414987520be40e985ed23ce0ebc09f816f0aa60eb4389871102920f946d083e906060d9411782e9062218a47449453040207b40de8211834641ac52842019e8e3cdc7978f611f063de404181d50202037c26b927c82930ea417c81d30bda479c2f583af027e0a140b78553075a1c4c3868711029218a40ff9053019e03b407380f311de084479b8f2f1d0e3b641008f5506d21e1c76b421183da0ee4108811d180108465c289dd231a2e0a100c70d1e6e3cbc7b08f7b1d0e3b640ef805b05de00bc32e8f792136213c7c1875924764e14212950882930ea417c91e7075e04fc2a983ad223e3a24044945305aa0b7416d8bc901d603341748149061e08047a38f371eea3cbc7c18f4d1ef23d6c02d823d042108060de81bf204e405c1c481ed8906281a0decfcf1f163fec7f2900302da2fda0a4c1ed037a3f3c7c58ff71fc205247ec41bd810606fc07f8f95204e40b480490292022016c20a803d037907b67a38f371eea3d347ad95471ec1074e1d7813f050a05bc17c855307520eb438987111922187c31181a90a3a) (ReplayFast.packedGroup 6 0x441c3fb87230d3e4b8a26dc6ef0e261c34388852519a2238443681170276040c9e585650b8e17ac6e884db077217848ff862d23ba14143e787d103fe05fc0ba91070fee18a439192e305021a8c748462daa3228ca2f0c3b90bc227b4313c9bb078227922f0c58315061634a628a748b070ee4103851d177e51248de451d8772068c8e08793220e1f8450644db99a2238409d83430206136c4f78bcf0b1a2e746e68ba689b71bbc43688e1022e1494389871123ba1f3c3ea87e10f32136c4e68a5503464704a2081ff076618a4331912089b7477429286ef09b62c1c2c68acd1b9a2b6226dc7d10fee1f5c43f87d50f32081c8e083f71abe34fc1d986f50cc619a46ac43078e221eca0a4c7110f660522168c13f19a204ea0a4c3a9127a0522105c027003a05020f6cd5508a1077e36586c902bb057408a41498e261c440a485ed02be188c0d0d475296905260a486ef075e0ea41d681a119a22384a91813b21c6040c9fb41a18e221c4c1d68149000e06a41d482f923ce00b41d7870d027e136c0f68f31060e3a0c02c81a10c523dac82980dd08fa368407380f31eca3b647af81df05de00bc32e8f6904160b447ab87890f7a4a0c03385611489082e7af82e124e21a947b841a180b2020c1d483af09b607b409f86171e7e082c10381c1140228245028ed90b020684a2982d505ba2f247b48f571e963d9c20a823d00823922183c3af027e0ea417c91e703da3cc4183851d00863b640e08f3e8a3b1c4c388862901e247d226dc9bd1542161455543078e261c34076905282930ebc1d483ad0e261c34a50815908460524188834328ea12b42f5878b05ae03341838194895b05640c99483008a0502211c7130e2208a431480f129050c466d8939f061a0fa20a4c1590dde334443684db08a100b638683ad075200b40a4831106561c4438982f9224e238408b886d19a2108c1a987cf0fae1f8443f851d0b062afc65389610959160e1a987d710fe1f543cc87cf23064b145608ca92382068c0ff86230b8e167435891ba8a3b30e49628b2486570cac196832f1d1e2f42256ccb90346510461b84519d1e107487144238cce0c448ef43859a7e46ea188c631005a21b42118713075a2384668895d0d7a1494a628d550206501a0a4c3af075a00b4a8c8b80805b0eb464c8007005a1c4c38886230c3e0be41d783a9075a1c341888451027e32440d481eb28ea45140a484ad07860e140d190311e6112b637394810ece122c33c8164829327ec2c28583164a05246154451a24e0eb41d483af05f2001c01683110e261c4431181ff08a20e142568b25171a2c2c8e0879722fa508a256c58118562dfc241c1a3024a3012228c02d08a205640aa83a908a2005487844518e221c4c207c61f228a0f0e24594be86231c448938ca70b0231f4a198c888293122ca40402d800e0be41d783a9075a1c442e3802d0292284464a85850b06329c9c78c7c82931c440a48c2f17062acc50781a3023a449c64d858d0a7a31e40ff8925190d05263888149137e2b042c18c93271e2aba0a4c71102920c444fd85850b062c949c78c2a8623146c0d1859d108220ec8be888f062226dc2c2942313b90c46a1189dd0b062dfc33b8f9d1711052628d923518722e3c0d18148805b0eb464c87110f660c440164385957e16045574311800e0eb418883850b0232d21c2c3ad19010c461d68503191d074e0d1851b02934e248ee40b58346146c0e9402d8b8e0be41d783a9075a1c4c388862903fe0c4438883ad016a001c389862903fe0be41d7802d224e05220e9ceab1fe105265928abf171a329c64d8bf103464c3c43792a2805b0eb436985c705f20f0c0168149156e2a245598fc1237a146c333888b10d618ac8ef402d875a0ea41d785c7005a3f045f383c903a62d62016c3ad075e171c016838487870ebc1d483ad15362f445b58c2f065a160409291bb185611843348c32870b0e145c283c1834655321c2d1bd11161f8ca2081d303463252188cac118722e3c6548a4b059b068c29e41d3824a477493987cf220e1a6c7c640b58e220eb42f687130c5208a42f580b50f7e033473284c7129902d62f687130e2218a42f5822905ae05640ca83ad07520c1a003c3af07520eb43898711016a5284003861f0c5217ac11481d30f660b341c28311164a2dac14291a5185d0a16061815919a221b420e8284870b1efc0668e65228e2532166c2cd062302d4a5087110e26001c30f86290bd608a40e983ad07520be48f3831105ae05640ca838502b20ea41d68713060f01cc00e8425083a130c68a80a1063a09ac170407382b20ea41d683072a4e01cc02193e1051e0dec70389a4870b08a41f480cd27a202344d6829d20010c460ac822919a221b420e830707d203349e8808d135a518c80042cd816a074c0ac87110f661bbc38980070c5208a430f85eb29420ebc1d483ad059a045c16b8cd110da107418383e9019a0dfc47d894326a22522183c0c3050b438c14242d7875a0ea41d782d71c0e0fa46bd830d273e0d0ca6a90d705c10b5e0ac83af0e1a4fec9e893cb060e0504a6a90d7002e266c17042cd816a074c0ac87110f660d9417c83a90e26001c314861f0b8e52848f3816b0aa60ebc1d688e11eda0c3c18882d70d0a0b347e18ffd21be0c2472283c10ef23c8c92982d505ba422c71f904c85af)) (q (ReplayFast.packedGroup 6 0xa3c31481ff12ce0fdc39f86670fee095c1a6862b0c890a3e2818ad883a7045c47081b90db20ed40e982d70fb61fdc43a81a326d60fd437a927904f60c543338257055102d608b88e1076a1c4438983e50aa6322ca5091e7051e2f3c5df8a83121e2ecc36f8123034602d429c92a30b8e176c2ec8ff30fd21f8c30f8623179222443fb81ff1dda4f0c1fc80d505e21cba147c28f1a720494583428f991605ac1478311296d0a3e1da83350bfe07fc31185c722623c7c48d888b01be075ca1887e324763fc43d0828f04310da6093802d034a0ed419a87110e260ea40038073224e0be42a983af06d20f0c1a987cf0fa2441c3ec87e10fee43f47f8911d23321b7c28293c3226237a497184d905ee05d47e543c3979e2efc54181a325461f9c3f487991122068450b913086d3049c01681a505f21c443898007224e154c1d7835107b20f0c20d836903fe0b3476185c7028a103a1b4c6d9076a0cd42a986230b8e3e24166891b02ea19a41b4441b876a2a145e081a31fe21f8c3fb924287b31b641da89670dea07fc43a88730c461f8c88385c71fe23e2454281a317810f0e2a98007005a049c0d28351075e19bc334950d172d0da619a888b111a1f8c3ee836d1f9a0dba1a8c6d9076a0cd4442835323761f3c3e887d90fc21fdc9b583f702ea19a47e641a5824e0ea4388871300e6449c01683af034a106c36c835106d22df419691bb298a19bc621436991c2149443693670b8e0efc8de8fc111161f4433794c523222db21a8c02d024e1c4438983a9075e001c89383ad00e6069420d83e505f20da41ec813f06a2171c30f862303fe06346bf89671d6e451424083c286a30ea41d782f9005a1c443898127224e069420d84230db2319c5be835118b5108e1d787110e260ea40169127075a01cc09381a508360be41b482859f821a6c142441b98ea2dec920919103fe1f3c311910727590f661d6807307520f940d28f6487870f0c61f43698db20efc62494d118ce0d46196851b232246ec3e787d50cce1cec414862b24b61502142d47d07b106961d4802d224e049c1d7811711c20c3c1df86df050a069438f83e711221ffc35493aa834b0efc0d285c71e3e1a8c7e0428596f60da455541a58e261c4431181ff02cb1a6c4b34127805a0ebc03982f9000e449c09383a917bd049e61383b9050a171c0d2812723fe2a5c60c81a302ca41fa093c3b9034a17fc08b88e1024d06965b08a6f07822d9a093c127024a12b460681bf14ed049e19783b9152222e445b8a97151e1b4c7c485850a36046c093888b111a224442687d10fc620fc3ff83510b364f7c971841b03490a161dc87110e26188c0ff8285022e238421184ad152e0b84369869b275112b60928c07034652da211c11711c21c445b38b5f0b022d6ca198b5c850b141427f41d3866a1f443f183531fe2045c0d188e105ad05963f387e91076224494c859c82bf17b44e74149999e2b345ce848319b901ce0a480070bfe0be42a983a9075a1c4c388815f02d652840ac91e700e614dc470886d1e5210742f581651cfa4484233862908de373424482850452163ca9983e9019a0dec41987ed004202344d692370e9e074c7798e111d35074ea838fb907123e8a0b2c15f00e621b420e88e1025e334429283a929420eb43868ba30056030c1f4828b27a101ce0e9815f0e221ecca508149005a0be41d783a9075a01cc0b285c708464f7c0ff84ac88471fdc3fa87d10fc6441c7c48a2906232c0c147c1a3084505960a4802d00e60ee40af94a10e221ecc0e9811702b20be41d787130c3e3a2c3118dab228a07fc29784df051e059418884239a4e04945df4311834652dc0dc428f8e221ecc58187110e26187c0ac84df1b5614bc31181ff228a3a2c1dc94a102cb1b4ca0a816527520b8434289ad019a199c147866485c30fdc96992c480e71c440af87b303a6045c0038073160e50543264073875a0ea40af94a103a6045c1d782f923ce05640a4871305ae068c0c98423032a07fc313831128ea17ac3c58583019a01cc212841d0986345432f831d05c20a8c7f742d79a5204945e041d3875a0ea40af94a1075e0b5c25681d3075e0be40a485e103fe189c316464d95ce1604566462d82be0564a5085eb04520eb41d480cd0f161c4c0ca80730b06109420e8f6f054a130c1518d150cbe0b82313c8db13162684241891285af074c2f5815f2942189c11482d68c4f057ca5083af075a0ea425645e1875a0ea40af94a1075e178425642b1856228ea256c4ad06860c422f0c149005a074c38887b30b8e0be41d781ff0599160e0af8229075a0ea4a5085eb0cce26b406683110d9601cc26dc41d0c850b361dc850507ee1fdc3fa8795220e46f40d041d38752057ca508159075a51d418841a1977e4704541415f829200b400382f9075e0eb43898711060e136c0d0858302be171c0e989cd15ce161458341d3859a295452181d313dd0b3610382cd0b0a357c2418bce859b2ed41668d288b070ebc28ed23514d22b9c08e8bb483430ebc17c8007005a052418384db0342322c28e85c7077246f444887ff25c61aa47e0451d875a1c4c388815e8343052401683af075a0be4003830709b61c4c388851d0b8e057e31181a902be068228ec3b90bc2147431385850b0629e228ecbbf150627b4103851c8bc30ee48ee87cf0fa2) (q (ReplayFast.packedGroup 6 0x522038cb930cda54345dd405d82360ebc00386f1016a459417c8073075a29cc53e828f14f500f61d482f904060ac40ac816b02360ebc11f80070de202d48b2805d022e154c0c78071024600f453c8a7514f619bc37c826b10ea209429d842f03be192201ec8a1037e0b5416e8f851fb63f4407e814d007a08f405641238406056408b818f07520be4158816b075e02d408d807300ba154c7c88fc901fa05343bc91f70f5204a41d982b5034622845d582dd0246097480242b582360ebc00386f1016a45941d68a7314ea19bc75741299f2203f47e4811720360dec1c482952026401416a803d29ba04a2158cfe923ce07cc6d842458df221d43ca8825107e14ec3f58edd085e12645c78ba70fe20244264423f816a046c17c83af047e0ac4122816f14f50ac61d78007023602d411f824100e60eb45c189e103922ed2122c3af000e046c05a823f04820be403986f1075a457c15889dd137609141e542b182360ebc3788007016a08fc120915f00e60eb408f8a73051f09145424241975a504c4f3423f95ae080a102cbb90afa2eaa016cbb5077200b41e04203823601741d78a6f016a2d7c17c8b61075a001c5ac8b63041e01cc0d1857d0a3639ec5b441498dde3fa48f39259019207cc33184668237045c3898ddf075a046c64c83ad0236049455e411b8292046c38981171bbe080a0a4c149024a0be40038713022e377c039805d07520eb46048c07041e068c10284ad29a1080e08b94152599069633982028293052408b87131bbe046c02e81a50afa162c54794151385069600381170e26377c08d805d15262b7ca0a91ec829301cc197800705f205240d288cd15fa0ee43698c0f229e469c2ec88d50fca075443a887f0fc6165c3ff838d047e4b8c17580df2519069617c800700e6052408d805d048a236c54c81a50df21bdc33386d51602080e386931b12a618c49ea41a580e60be40038149048a017454c811b022e21f443f883d0ffe485400383ad282a32ba0a4c32f118e23245778af50772303c8a791a70ba61f94101821510ea21fc07f828f0355046e039832f022e001c17c87131bbe06941208149024a046c48c83b9181e453c8d385d30fca0914101821510ea21fc04181ab118e0a3e3f187ff24520e348e592e283bf077c6aa42858c6219220a4c241034a1c4c08b8ddf00e60be40a48add15ce09162e6914e829309040d282f90e26045c6ef8073041e303c69481a500e609041078c0f05f21c4c08b8ddf075e068c122866f02910916107832f0df2491c43a887f04ae1e543f187ff0fe20e4c1fd80910561090638981171bbe01cc00382f90482091469081a315bd0916003812515f1090600381a500e61f94120812515f9090603980070e26045c6ef81a50fca34ba0d2c713022e06946ef807300ba1bc400382f917ea056412094a90b02348456f81a3050a091410242858e26045c6ef800700e61bc41dc936e848b07fc0c942418de2001c38981171bbe0be4039857d0b0e2b14663820f034652dc9b74205a88a0fda0d2c1170de2001c38981a51bbe423a0d2c241024206941098205048a1b5493d82130daa3ebc37b4245822e09146d9950d15a50916a868ae084832724102c11700e60694092811d040a083c1d68007075e0904a86811713d236cc5174241981e045c8e1887f0ffe28d46d985f0840b28746d98a1a834b01cc00382f9034a29344e281a30fca29720d2c00723da045c389811d15be14942a7845315a101ce08b87131bbe01ca0b2c3a9075e001c5ba8a7116da083c27b866f0a2904666ff8b7c80e70ebc1d48bd680bb001c1d783a900ba0594039857d154a04945ba407382ca14dc38983ad07520ebc02e8073000e0694092811916e9069617c83a9000e0ebc5528aa314e23e3c28d92b9085e46dc12b81918c5619220b2c7130752017408b81651bbe2a820b2c713075a0ea41d7805d00e61b6408b800705f2377c62a8c53041e059437a805d075e0ea40c885cd061d064638983ad07520ebc02e80730d4e183442e87ff0d520fea0b2c05d000e0ea41d683af0e2601cc62a820f10fe1ffc4c0830e8233083c945830e80e7045c54d8b6b024a377c617405d8db2001c17c83af075a0cd4039816529be064423786f710ea21cc41287d9040a017408c812502462e1447e8b810a3614ec932886b082e12bc5c44191875a0ebc003807302ca537c17c83350db21bdc43a887310fa1f8c41287d9107a01741028119024a048c5c38b8511fa2dfc0d1851b0a7645e427b8ff1072621ac20b85cb0b9e183c1e28245041a483a0b2c073022e1c4c1d68ddf193102d6389948480e70cd436c8553076a02d48808e5b118a21d443994310fc61f643bc807321f902d61da83350db2045c0038553075e1c4c6ef81a50fc643f47f880b5066a1b641da81a50fc63fc487e86f102f606fca70819106de1d143ee887f0ff205920c8c1ff0fa2045c0a2943103221de43d4807b22ca4bac0e9c03d047a096a0d2c3b50db21fdc43a816587ea049e35486f4816b0fdc76187f902e20c243ee877900e70db492982f304820ad2016cbad0b9a2eaa003c2f9075e0ea41d68007005a01cc8938127034a0da405a81d3076a1c4c388816503fe188c2e3828482cb1b641da81652751074e3888713022e238405a81b90db20ed419a81d315ea1934573851b0a72) (ReplayFast.packedGroup 6 0x1f443fb8add0bde34a2039c2b300e654fc2449482824f3edc0938549083a2e8c9f0414d875a02d4016803d0e26053429294c5287631da0a6d2cb193102d601680ad065e00f400382f9075a1c4c05a8c7f19462ae44aa94c50346325c28d814d17d6477424187cf0faa460c3f0879910521fac2ce838f039e150426a81e7078a034c39a414d875a001c0568959005a00f40d28cab0daa0cbc33491ba816b001c01680ad065e00f417c8553016a05340d18cdb132e34fc8dd891506a230540d286691a9d0536016803d015a47743ea8829000e0be43898ac715de531456f851b0a8210bc35740b5805a00f405691dd0f9e1f84003907f029a02d457e414d805a00f405691dd0f9e1f84197838f0766221c00382f90e26336c4cb8d3f182a53148dd89151a42199c2c2931b149a2ac46d840b5805a00f405691dd0f9e1f8483f87d50f32001c0e7809119ca00b401e80ad23ba1f3c3f0832f20fe460c00382f90e26531465b871308964c4c264866709324d248dd40ad8752001c634814d075202b401e802d000e02d42be8c3b0ed6311205ac3a9249a2a8410780b4829b02b41d4802d007a0eb49658c2e823710749f040ad875200b401e83ad015a046c0a68fab17a105361d4803d005a1c3438983ad015a046c4968a9b0aa60d94a868c330daa3e5c37b891510ea21f419587950f0a20f409489fb1bbe052609781351aa904a610481850302072c0e8860f01ba00cc3b08ed6824f14946ef81239e8210742a4411b8b0e30ac6e68c2c815b0be41d48007005a00f4389870d015a046c2c38a9d1b9a2a7a08dcaa3117e149408d8a8d137a377c09781350a92048c43a87d106a60cb40f68a868247469c556411b823624543698aac82371acc37b887d107a37fc55640ad805a00f410780ad016b02d41fd927b0fee04663598f18816b1aa41078faf0df102b62c380b50e26377c1d4858b0b0e046409785250a92014c016803d0e1a02b48cb87f70fa24644a6281ed17a504664fe8dcd13fd02d61d4892f1b9a24c2056c3b30a4a1c4c2a48ddf07521c34091805d27b2310a02ec713298900b601e800705f20ebc1d483ad0e261c3402e80b5005a2dd45b58b73015a2dc42928ddf0a9204642c38b6d1b9a2dba08cc20f02360fdc72d87fd16ae20f408c8fb6823723ec1d9812316ae0efc5be41198b8e4c9a056c20f0afa35dc08c402d800e0be41d786f1007a00b45dc80ad175a046c41188cf22ca1dac5d0411b8e260ea41d782f9000e00f41d6805d016a00b45c380ad02362ee45d6851b0346460c3f087eb0b3a221c24c85c716c6049c43a8795039e02442648ba0824f049c6d585310251049e3789165024d04a648390f082372ee45d6851b034605ac378842f0a82208c41591830f361fac2ce81cf0932171c0488ba1098e046c09481bb1e6e45942c08ecf092239fa094c53102aa448a093d35f0df1046e97f85310206448a056c05d000e0be41d7802d1772068c48383ad170e02d4389870d0a4a377c0978549026a02b408d87f710ea0fd4094845116c61b640934129920e355208dc7e3107e3fc41c78b630d6e1a646d540ad920e0ecc1da812316c500b605a805d05f20ebc1d686f1007a00b45c2820f015a046c2e382cd1781046e2928fb716c20ed476189671cb6051433385870aca54545c940ad80ba0be41d783ad005a2e141078007040a303c5e0402d816a017400382f9075e0eb401e81a3005a083c056811b170615f446791852341046e1d683af007a001c02e80b505f200b4056820f11fe1c4c38685251bbe152408d83b302462d641e48b8e824704d429286ef08a2107436582511e81046e1d683af00ba0f045c740ad841e048a016d1c10f2e1e6c3cc882710ba1ff4056802d1706046c091c5cd171d046e3058587274100b62f783f707f60ed401685c7023500b60168fb716d1046e355860c816b017400382f9075e0eb401e83a9016a276c4f289e713ba068c8e987990ffa17bc4f740b5875e0eb400382f9075202d45ba8b6b16e62a342c5811b10ae046208dc3a9000e0ebc05a8b750b160eb45b588770dee059436a846116ed02d602e800705f20ebc1d6803d016a2e1c5dc820723821e643fe93df178d02d602e82f9075e0eb401e80b5170a07245e040b58412162c8e087970f3621dc42e8be90df102b62be88ce80e71494038cddf0566113c21f84511e82438c129939e80bb001c1d7871314fa01742c3857d14ea531453c405d85f20ebc53d800714fa0ea453883ad14e6154c02e8a6f076a0cd48808e5b118a21d443e887f042608543f1883d0ffe43f47f883f505d639d42e584f50c11017602e83af075229c41d68a73181e2a1202ec3af000e29f41d68a7303fe084c4dd815900ba248453a405d875e001c53e83ad14e6084c4dd88b50e2611bc02e8a790a4a377c09a8fb709d6152420e866108cd01761d782f914f600f4467882910fa470ca868a7e807b02d400382f9075e046c1d680730e2600f44d68907120a240c45a857d0346091201ec203016a001c17c83af023601cc37883a9075a08fc8b280ad007a08cc120805d04223f3c104820f13b901761d783ad14e626ec0e48a84807b08fc02e81ff0079017610183a905f202b400386f1075e02d408d9165075a01cc08b805d1fda3a140d182d5170a01c484083891d5d02b60dd8113004e)))) (q (q (ReplayFast.packedGroup 6 0x55409446378b2e37f2257c447067612ba316d50d0cde2caa1cec39d080518ae0158d5519e5189e29885ce8c3f1abc59945f19c36192c294852b8a56098226dc4db0cd234342f886690bd71dac5a744db89b64d1433386ed051613b490289ad08be0df226dc6670c6217ac26d933e8c17136c13045eb8c1609ac2f58669169d182e30585eb0cce553c3348d0c8c1717ac2f8c6690cde339a2f5c631268a118c5e593cb0bd509861388261005517ae4d6866706e24c54138802a8bc345ac3f745db8c6618d425745d99cee462428845d59a0e15f467b45d395d22b7a2e7c6ef2811172e55d8207041e295a2dbc64b088a3652094c6330251028e4bf80a3092d16ae2dd87148b4b42ac27385968b374c8467045978a4e16f480a81050b6d160e022854e8aff0f7c1f080cc8a830df41c083df0d7112be09c84ae8a77107499e44438b8a11542a5854908863d0222ac5c50a5243fc7a084550aa114d66ec854a8a671b4c2e691768a5f14bc4f08579175114be2b5858513c5145651b856b0af2290a27fc4df175d13a62778305019912be098802a82a70d0c0a944ad87aa4b7224dc09d0995120e081838088a32edc9b2444f8d4e1a6c9a3443f84da0d7a131c3af066e42e4131835a886f14bc31b4327845a0c9a211c1050279106e1eb9368882f1aa434d933a82db05b47f3440f879250442e681a32a950fe629285c12ade23821fac22b080d0fa65cc85cd0bae334a1ecc323291a48421e5c12523750f1e3948926878b170ca1043898ae20e220e6c1cd0b410f0e87f854a87833dcc4a7439d817e03241174393a5f20e3e092811f13bd0e3619c8e1e871317247ee40d5840e04747c3407381aa01ca1b7c08929aa00ac87f836d88861f7a1b4c39723cd0d560818162821f043c0b143518e5208ac2054307860e0d821a6c6cd1ad90cd62de8df88657486c3a4945086230404187c59503550c1e366854e85f30ebc8d942f38cfa113437e870f1c250b76383934b245d091e31a82470c890b5e12c865e85ab022c8f742cd98f632842b48c9a856b02040438eee8563020c3e6419f8c0a067a147c0c11bf60fa212ec3a90739094e26784fb25b6025a128d0ff0a9d09166799390848315fc516423f8a7200fc21b42298e0a1b3c29a85330055085686b92ff0c9103e611480f88427368c9fa806484230ebc6fb420589d212aa101c08d2209077e0418c4683431554184419f899e03847389352831f07cc1ca94d282cb02ec0648512829b17342e48cd882534f848a241278a5a159208dc759012d019601880d902f2019206ac5530bea338c2b98a24816b3ea46b740ad98da39aa039c5f51492335c2c48d4280e316ac85185a50a950186263906f09850176295813a805b14ac6844007860e00b45818007005a0be418381df034254341d4806118d61c4c38680731a5a01c408b805c80e3354c0d189a7024e477460f87d50f324704103807114b501ce6a981a3024a508c3e787d50fc21e6405a406180c200b418382f91ab50186039806103be083c01683070752068c056882510aa0354620857b25290356183802d07521dac62640ad860e00b41d480730346018428d81a1024a233c2a0857b085e1abc620407383420184092853703be083c01682f9060e0ea498787970f2645f4413918300e63b74554811b06a901cea118c6480c3077c107802d05f20c1c1d480611a4e31640d183a9005a0c1c0ef8c59015a0682030c1df005a0be418381a10e260184039820f01aa068c60c8ddf076a045c7c340d59bbe045c8428127185101ce03081df000e00b417c8307034254341d687130e1a01cc06a8a53290a053206ac20f023a080c0b2406185f20ea4183802d18ca077c0d085530e26063c50480610d6e0cb4198833301aa1624a628c4081ab0474107821106ae035409487fc81ab0474107821106ae24fc4a0919d07f60bbc102885510ae1e543c181cb03a206040cf80d500723b5c93e87690ef2487c24d8730840b083c10241298f0a1e6441e812884231f5441e82059bfe31d2030c11d127e083c1a98e2f0faa1f443c28799107a1fdc0e581d107f6067c06a82ef298a31042c49327030a172c030872e831f1c4c6ef811707520c1c016894303be0684a86870d031e01c62928071007901ce039803c840704740a641df875a00b41838cb48393068c24194230c064e6c3e741bb878e233a0d0c307034106960d188868343001c17c83af005a0ea41d68713034a2dec5418bbf03462e345e2820f0342215430684f109ee2e6c5d28dcd1766146c74f80911af906865bd8a83177e068c5c68bc5041e1e5441f81a12342045c6ef8bb2834b0ebc003802d05f22efc5e285cd179d063e5f0930118e905962828d5e829b5074a674127a322464c443411b8a36233c8d087eb0a8215ec2e580410ba902d683f91d31acd02b6a5b8d3880bb377c696403d8a4a152408d8fb6805b017401680ad007a001c05a812724e63592093c66f00b902d68ee87d710fe161c33786f880bb00b4056803d05f2154c389870d016a05340c7816500ba531429291dd0fa21fdc4618a8b034a467409389c0834b0ee4566405da3ba1f443fb87d50f3217bca67805d19b90596016803d015a05348ee87d50f3202d417c81a5299e05920d2c03d005a02d49658ae2831f47743eb887f06a244020b2d2cb23ba) (ReplayFast.packedGroup 6 0x3ba40a48dc682670ebc1b088bb04ea380c1ad81330e61069612181a5023e0be413d827310521b642f586f510fe1ffc43a88250fc629b459d880d16360ed444383f70336068c0df8b4929923cd45a042f9834a1b642f581b9065a09cca5891bb04ae045c7748a6d024a2cea139c1a51665090e0d2824304f620345a686d90bd61bd443f87ff04e62c6a13dc1a5164509ce1da83f7041e29b2121c1a503721b642f586f5065a46ec08b88750fa24bac12b8b4d14da4b6459d8ee91665069636c811f0bd6069412183af04ea1d841b0838d022e04b409983a1085e112c13986f510ea21fc3f188250ffe16a462b8c3f0b02150a139c7610bd6326464085811f4a1f92121c1a50db2047c2f581b9065a110c13986f5237621cc43f91070ffe090c092865d1a6d090e46986d90bd61bd443f87ff10e61f6488388750fa20cb45828fdf077e49dc9d58de922ea0fdc346868b0632075c121886284e7047c0d281b908860cb436c85eb157a0f2c64c41a58db2047c2f58c8f0dea21d443f87e3104a1ffc0d283af0ec222ec13a85a919ee312c3fc827328ee0be42c0812d057a110466041a5834a1b642f586f510ea1f4442681b8834b1fc436c8c8f0bd61bd443a87d10372464408b94b104ae0cb443987d90fc617046fe8d6d0aa2116456a897b04f634040d28c4a8fe31b642f586f510ea1f440dc884d0db2323c2f586f510ea1f440dc9191022e52c412b887d107a1fc456a8d071982083c91185871e55213656a944319ed20ee7748453297209dc128436184ea0d8441d86cb26ed1f9608b8133025a1f942a1483b84ea22ec1b0952f0d9647ea1b9cdcd06e621b2414c1371047114c756480d84de45523fccdfb28ee045c099812d0a86355492547f7888a115c01547f1889a3f5c2a64443a98e52e42214455a98e114ca1d936308a91f9621783a08ec304dc1084751a59200aa398c44506791c6e13083708b4b149c81990aa823f047c2d289f70af216342c28c1317f2302c6e68c028b4b1b642f585a5142a1bd443f87ff10e6441c532865da4ee1a7c9d545a5823e17ac2c285a519322b8c1038967077e34da2d2c71b023e163436c85eb0e621bd443f87ff0cba2b242d28cec8cbb1b642f586f510fe1ffc6e6865c8e6332046e68c8e8e37047c2bc86d90bd6327c37a887f0ffe2bac10389811a9509ee87f86cd0ec20af413d928104b91bee1328648860f111450f413988a6383208fc5eb0272047c5f789f70df221fc3ff8a95040e0fec58a8315000e543413582df21f61d4434082a8823f047c183871b16a90c1e08f85eb0db21bcc43f87ff10e6441c43a87e30272001c18394cb04d216a439885eb0db21bcc4399107000e21fc3ff9477022e1f947ef8b050df629923f2caff14be16946b54307827217ac36c86f310ea1f440dc9191022e4b3447083068e6331cc7ef8c6e823f2c8c50a85eb0db21bcc43a87d1157a23d40dc94cb104a09a43988c99242e047c6528543085e1abc3248633191e1f6e2df940a8e6309a42ed8c8e8cbb28c43988d128ab31a4486641398272156460589f718261d0c54a45598fb617aca65865d0de621cc88385591a8a327c7ef8d4a8ab304e43ed94cb0bd619743798873220e1fc42ac87e5142915662f586f310e620b40a385588fe332646988fdf1a6d1f9652f8fdf14c91f6e0dc81390fb6302c98189f68fb717ac37c88750fa206e409c92cd23210e4e87d82a6871f0e3c1c98a748f9b1a04137954e85230c0414846fb840e1bea3b0d0ff057a3c3a3a8c2df05ce43eca46413982721f343b0865d0bd61bcc43a87d10ea206e22edcdc7298e176a3e6c13904de23cc5998dc70bb7176c7744139827209ac3b0865d0bd61bcc43d883903721f3454a8c2113ee506461386b51fc51f367d581171dd228c43c38ad4827304e4183c2330c5e407a09cc26b11760ebc2e08139088e116419e835a82730ebc4c183a102720c1a354c6810d5104a631881288053008401445e589a2179210dc0e104350da60f98368844717b411147c18cfa5452253c5bf094d0ad604182b48f7b0dd48104693804e1a4a006c05b00191ede6fd94888f170784a39478980622ef23c3c6d92a351e0e0ed95448ef705f4aa145e583b617923b7c5bf293d086e0ed821a8e73021c39c445f8cf6117a3b4c17d0edd0e8645d953883670e840d947618bd619d48654751a64a29b22e9c5d30afa15c456d474580a6373a39dc73b0ad61614501473b940215e4628473581364602398cad51806169610389808b2f0274172c2e705ca0c7416444ab8b2e12ac06481430b491cbe12090ca8e47084470f81390d9a0db419e471f8b1a15d452342c58b021634521428f858a0aa2061c0c3051d1c6e2f583bf14da54a44eb426d84da014c1b142678a52099a316c26b06460aba2f5c62d0cce19a42f592651f3e09ac59945eb8bd63432220c4412a711c661918b328d53140c35442d985b238c237dc6f724f621d418a879525e20b9a362c72925a91aae394822b12491aa62258d8e8d37045c19a469984560662342c2090c1d19de22686ae8ce7066408181968cdb15f42b88d1a84271664109425f8036097ca1b427384e604cca3b465d8daa1972332cd330b0a2982331cd330afa3582330c0510055106e1d2841a8147436c051465d8dae1b64608462d8cde18b43348ce68c9b)) (q (ReplayFast.packedGroup 6 0xf7415483a18e5208ac1e3874d0e261b1431183a10a02022c2fe8c35085a124c32240a3849e04b4051832307e9102667b858514610fd600a8133049e028c20582a98bd61a0409f841081471ca43d7801502660fd409f8729049e0fbc2f58681055e028c15484090ec60e94322864b27f612444dc86211db23d8c7ae8f7d1e723d3c7bb80d70f1d0dae38c836a88171ca4115840b0e261b1433d84910a861a62208c9b91edd0dae394813316660eb42f882df05ce197c1b587150822179c324863527c51a5e34086968e9b08ac9da45cf8a4a111c2e781ed88b207b2255c6371bfa383420f84aa8be31ca41d685f08dc34f0410a424f8e32093a1e5c33f074a0f54716876307951a5e09f89b91f0119ee324864b0536543a339d35d241216ca127c133049e196633a8ede84ab0d0412a45db91c2334429295230b9e04ea127c1330bb62ccc1d682df05ce197c153824f07aa101c5bc88530c91189e1ea93e286f74efca73837a8bb7176c099862716660eb416f82e7049e197c1534627867e0e941ea92df25e60b9c6d8840701ce547a2edc5db0266192436586bd0c6a189c59983ad05be093c9f1837c8c57056409446278e520e942f8c3d50811176e39484111665124e115849288230eb41738b79082116ae191925e8a6713dc2994573824a1dcc8bd86f28927124c0cc85438ce64bfa099c11f1666484495e950d064604ca27eccc10b0e341a265d1b9288513269778de486370bbc1f8831a895f0844a9980bd0591106e53285851a6d0afe15f841a858b0b146678585144d0ae639482b8895316ec2d944a58ae6472221ec1e517150d1e05d834685b31d3492c8564812706cc21e8092809b013416c443f8a16430a1d0d10d0c510e4e2e093f086c74aec695435f95f62b942b38aec851335042bc8a5884df140c2544015979a0052061c507228d024e6fd90e90366439c15d84fd143d005600a809301862d4a096c44d2369030e06180930029030ea65826f0de209b400a946d066e136c6eb91550e262ccc3e685db01864494324940f0d921af4319843f0ede0d8c252828905360e4c1bf8621020616cc6aa85c706be012c1d084cb1e6a13c4924908f278e2c9c9848b20818709bc59985db0f9a0054a36870d1bae1324257812d2a4a0a1c06144af885e045c26d86e10de219ec25744c984de00546eb8b330bb6014c09e81030f9a455413684c90c764fec6d0877f262d1326378826f002a375c59985db00a60cdc09e8109085e1f3408b946d0e1a136c36793dd0da215b4257c6f310ea20942a1443fa53a012c927809f098602fc93a40c3866e09b421f952b018618aa1e5c3cb073d0d8e19b8381260a0d8a1d0c6c907264fec31094e70b650e4e943936d0b650d8e19b837d04da375c8aa92e7070242cc1534361a49e130a0e5c20703950d6e08f8d10869b014c0258d1c84b345ac12c4015979a0052060d37121b900561368015075e0302148d2b7099109d6392910a8197032c94d4269a47a34da133c0bd017e1a5a108d4bb05bd04ce32f8392802b00541368bcd023e04ca098c2af05220aaa037d0f919850056137806f002a0d6c1b086cb271901be137806e8183047c5a9406f802a0d6c36586811b31005600a862700de030413785f08183084400a862700de02e42e0826f06b61b341334015901a04c413680c1017208bc1f28269298600540458d8513e2227444b88b3114904c609882751bda04c432e826f06b60d8414283a110ad0ae638285aa84cf4d6c2a44131842204c41a6835c826308442e0813104ce1524257888884cf1b34133421184da08cc10880b91bf6030c31382692986005406280c1046617e41b18d1f1d7a0ae449b893512910d8e44d88a7115e227444b840f114909a600a808901163ccc4f88895112d08461b1827506c6387c134886104210d8e1b18ded0cb201141378dce8cb309b408f8233074236145e68a62874328f413683a124020d6405d80c7109e1964414436384de0d8c1ad88618d9612bc324485788d24f84a3a484f818e02ec194484d8b96284a414c32929491fe66b185d11a911fc605a90ce8eef17cc3bb47e5852e432a341c68312e51f6605a90f48eef1d8486441739d7e408c0b98fb08ec334f4a988f430b9235323a2cc230de9189e72f807d008a0d8a1d5c0270c4d09b61378965075645a4365864904da4d6a21bd22d086e00aa398c1290c911a6e0c98f048beb4b7c1ea83cba7ce0dea039c0730bea0f2a346c5c5099105de83181771f3519661578659054d1a2e06992068cf74edc6a48d350ad233aa32ec027003a04f22f8cdcf06c5150e2a18b3a87d30fa45cc814d19c916a606c821c8883559420443278e520c9a1e5c3cb0b1215bc52443cb94b615dc6a143b5822e1dda1d0c35b06ba014489c438d816a1562099cb53026634421c4cddb166509d6701827506c31d141b143198d0211342f8427b9aaa438c7474273a746100a121c5030485069633d9490823f06946018273023e04cc58a4273834a2a5413d81b9023e09cc22a8c0b25ae16043548bf885f341fc8fe91dc84f7069408f8c1d04e609ec4148c0b0afa17ac37c8875104a2c541d787e506c109ee13981a517de2a5460e820f023e17ac0dc92d91816546422981491826095c2b8838926561a6c60b4273834a300a121cd8f0cf652442614149a98e) (q (ReplayFast.packedGroup 6 0xf1203ad5230276438c241407380ea17d42628073014a0c640a182510ba900f627c803c82871dac12f40a5814a46ac340872f09b60904228838c814b1a0423785f506ca14dc22693350d5e029415884db0402419c85a908305f61ec43e38143053e01e4326854882873afc01a843a814b0b1c147407380ea17d48d5814309b601cc3948321014a15b409f8515138e14748ea83b310b626e2052c073028601d41908237014a397c05f846a814b01d40a184db098a01cc2e085e7064208dc14582ad04e2029478982870a122f0a143c5c1043e1014811427184e24ffa11bc5c10ce600f4143942708a63c1411b428b8c82386a143c2a7007a371c138c3fd2a1d01ce8d580750286136c039827104d60f62138c5f504a3136c09f89b90a2901ce03990cb0cea14ac01e826b0b35050e0a191ab08be15b409f8c8b1ed9050e8d5807323560c841c64075850e0a2c0a18299053a0a54138807500f213e401e82510526097c2e5429385160cd2128c4f9007a46ac18c844d21fe193412886470c8a0414a474271853a0a5414591ab1e0a47641e582710ada432c26d8b1116862c744ec83ed167909c68ec91ab04022d4a0a1c271028604fc340862d08de0a2c29b844d0562136c1008ebf216a0a4c01a909701b601a4160c74b0f8e10ea158d1ab16a5050e138813f23560a2c1c484db078617042f38e97058209c42088201052618e40a14201807a05ce229864a82873afc02c908307de0d94100909706aa050c06d82eb1f623fbc0ee82b106264a840b9441185160a5c295803c878701cc295852e8713117c8d580730a5601bc21f427185160f0c340862d04e20e2426d84108713175419ad1ab04820e32138c3c30d0218b41458287089a0cd4339827104a21c3c3898388866b113418c8335051646ac32243c3a3560f0c2b68f6d0516189c2ac43c385160a1c32c85c10cda19cc13883c28ce73ba401e466d8cb2117e2e085e708bd196614591ab00e614ac6fe877709b614be3f2803c8a2b3db439d851524e614ba327d26f06ad0c4e84b8d7106263c4a326d16f0c99131635f84c48c9b1c3c75c46458d2217cc3b087f08c73133423546278a3a1a1c4e3458380fa415c2c145978cfe52f213bc5f304ed13f6313861f1c35095615e825480af015c324431f9aaa18f42cb4245888a115c31d90e30056091498c815c84ef1d8427e401b803609dc04e831e8c4f18d437d461f8d9247cc87f460ba67215c438b45f18e0a16fc70e453189ee33aa193c6ef0a61097e39483ad06464af442d832704be189a2f3c26b257a0f6497b89b485934af477182c882bb0d0c0ae45db90623e722eac4510b971a0c59a94910fdd169605a86911f05117e39486ff16a51146376845f051618c49a28bcb08a110b60928d8d0859166e2958b3286434d14276859b06421a522cdc28b0c621bb433a934517962edc30586588a570db43a0852b287516162e885848b17214c9d786428b0b18247118f9c84c31ba433886fd201a3e7c384863105162edc20e82608ad7190c32280550489015e02b8d548a87111422b90e283a345fc0e84533a18a2c0a148c2910a150f2e99686ef079514c61a194048a13548c23444fd8d221f621a6d517069a0172262c6c90d9a1142257cf0f0a910d862e283610d19090e3fc8d6e844b0d04a9e415d8a620572100c22528e1057e145815927a2351c888815f0402471202ed1d100ba545a016c5c1002a373422491d12a2e3474121802c8927378499944479d7e132478943638cda0d8a216c1a31db910ae28185c3089255fc70d8bc30c5210ac95084c4883729b42b98b3a88170eb439491151c351026400935287eb1d2c03543b1800e0ec2051c0a305c90fce0a9814087bb1a1c5d843c18b7a1692010c01b0041095631c825486db14a41b642f38f820bca005d2a701921c1c1f2828b0c9e0fcc005436f80960dba1dbc1e1076d0e861f785ca86d718c43264021804255b2158c1dd05610b3623782cc855f1b7444142898b7a0f046fe42538b0215ca127c2890ae2162c52340a5a1b60294a4b40f98a1201dc07c41bd807a543459941918d7a054c6aa413399fa15ac67b412d81ae094a051c04b095d00f60de803d014604b427e403d814606f40998015007a093c67e8575198100f62e094c50079028e0de80a3089a187a051c191014617ac0de8d1316661bc439586f910fe1ffc157836b0b7a2c5a1b5cd07198214cc6804191837a0644127c44d1fae386a0c8cd13002a04cc0de803d014617ac37c887f0ffe21cc416887b107221d43f187d1037234345998c8f15aa093c17c8c4b1fc6064429383a90b821164223867304220e5c0d942dfa51e166a157cc8f15aa341c2f78c4a849f343468093c919f900f62e0803d0bb506f667b82af037a15ac67e41bd855e10240998b33002a06f467b8d0d0d5e17ac36a86f510ea20943e88015037210bc960812515a906f6003862b0c9219149bd81bd049e4d6432f82e4855f00542f58cf7037215cc56a42a9a4b20e7a127cd47053a4d62051c24f025a028c2ea82a9049e00542f587190d020abc34b865f1f750aa6127868100f618b4599422d8d0e2c12051c24f025a1c64127836b0266028c1ee83d507b60ecc00a85eb07420aa41d682df05ce02349f1910d0036028411684030b8e3f0420d42a9802a04cc12780a307b6) (ReplayFast.packedGroup 6 0x3bc82a8079012e418405f8e17083a122423282b105050b0ea718fd485071ab4833427781d20ab203cc09720c2419403c82498c02418a102c0ed050505ce017826725060b4a03cc2c900f21d64941817320aa03cc07782e51d4901e683280790586417c21280b904ee3a9407780ed20aa402c17882eb20d24144102916b229240ac2df90391ea23dcc124866085ff07047ea42e5a01600bc13382d28587025c83084d104ce0b6440e881b25064a4493082c320aa03a407980ef1dfe402c752802f05a753f483142c384ce025c8308e1705de0bc4175905b20d241441618eff229240e412482e520ba01547058ea501da0b4c0a9900a85cb41ec2ca859906d23f52169c0bf01721074244802b08ce456c32d93c08587414404b906101ca3a9417290671a3240e416982c285cb41a404b90612462125482e42d984ce025c83080cf09f501e603c82c99dfe03a482a8173812e418435286ad20d205cc83342c78aaa418a03cc09720c24194268826700f2402c0768ea5005e3622141cea504ef00bc04b906109a2099c6c44079a0ca076c040809720c2134413380cf29f207fc133809700b23a9403c840312d5099e04b906120c611f4238847b1d4a417483380ef04bf48c4123d05504771a9483440eb838a2054a184097812e41a40788ea501d6418c11ac4790902417407ad23120cd03ae07a80f11d4a03ac7678efe845307047ea8105207d069e8998fd482e7195413340f581e23a9407a900b01ef05fc8314097a0c603c40758eff01ea402c07b905d1d4a00bc23c94fd0e9649840788ea501d63bfc01780cf012d055e1cb905082a740ac7a840f79196121405f841d22b603dc82a82f101e23a940758eff005e020407a900b20c605fc0a980b71f36055c26b905f096244642f4850a82af075c067923282a703c475280f52016418c0bf855301ee4154178805901d63bfc04080cf0176419430184d903b636749cc81c10b2a0b647ea4115a0163a94ab4817924023d42062c6710189032e13581bc818b1ba4382900d24ca18c422b85430d9e08a412382fe81870e3c50e8ac5023a2e4202bc26b00ae192ca86876b0196002c13580570c96030c22b91df0d9605cc98d876b2a1a1c54889873505c612ec26085b705ca031403e811507564eba08ac015270e045409f8233138e054c163884c82a73cec7a28f3d1d023d2423f823a822b04fc11992cf0c5e3d2479d8f451e7a3a04335823a818b09ac02b864b00161c5426080c50b7e0b8c88980c308ae477c35e81530dfa04520a9c16b0bd6047c0c88299088d045613581732a1a16dc8ef876b04bd030e1d683230189015e3b5826b2a1a0054005867f0186015c0a983ad23b21c548898ddb05c602742df8d55046a0dac08a4153aa1a030c31d86330ed61f6ca8680c30c7618cc3b581a702ae09ac0a9814900ae030c31a867f0ed65434005911305c60c7c12fc36b046b466c13b4157962e16fc00583a9222609ac0a981492a1a19fc02b80c30c761b2c3b5838d23361cc40ac81571c1d054ea8680c30c7618cc3b581530b86502a0a9d50d018618ec319876b02a6069e389940a82a7015c33f876b2a1a00540058ddb022b04fc645908f0b49015e06186350ed609aca868153000e0b8c02b831f022a0eac08f41158c6a4af49f1885a80af09ac0a9800705c6030c31a86bd0d961b243b5950d00ae476419192bd013a0aec6aa81150592110202bc00b02a6001c13582e31bb6030c31986350d961daca86811f00ae0b9c04e83ab1aa9015e135800705c60054152829b064e4e7c015813f013a015a0a9d50d0ed6214c06141159e0a0a740a9811f075a216c71083c7257a1f148ac913d0229030e3b5826b2a1a002c32480c3018a032e00393ae818b1c5426082e68187002c13586490dc60c740d38379018a032406180cb05060a946e3867f0ed6005411a8713000e131c8cd8e9d072a3c4475d816b099108d6005826b0c921b8c191867f063a069c1bc80c50192030c1928235099a032c141829b054a11148fd876b2a1a1c5425d825f275e0e0408f8d6f016a42b497a8f151d82410486790b1206a00e423e8d888703438c3be40c38016030c16d911286f309ac32484450ed6543423340cb84d61924222876b2a1a119c14d832304d6192422291fb0ed60f8c1bc80cb21a60e02065c32301950de614d8323019647ec1358649088a0c8c1f180c900160de45db915327f20af46bd42838ed609ac32484451df1069e3b5950d1c11002e36187050e1a543413591df0d22192400581a7225e0b9c152828280171b1c35d87070b564a9c1f2800b2565114613582e4841317340d191c683a3047447a820903a110fe06c8d9c882315dc8d743ed8ba2113c30543d98ba23c843dd43cb802a06e21e1c5950be50e8607f839d8b321e2a1cac13f25ea14747b643898412173429e435f8bd60f9a1aad4b90c3e50ea19ad4492ab10c8608e8209283d0be63ff87d70fd20be218cc6f5258a1b5467443138ba60d7a17dc2ed1fe90b1e0b58abb0742082465542b18ab6195a149c5190db617442b387bb111a20bc2ab428f877a3b849d784c2849b157c2ad824c851709c49d2907a80af1fdc02b42878caa398a138c4cf10bd097e27593e122b64d0a128c3951c9508de400907a840300d4033942f01b2403a0a1ce3308d63b841ce40a58e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e43668595000a16cc2df871321563f5400180e7201606fc7a88107014e53541ac83390676028a002c09720c2000483284d100f202ec088818f036a416c1cc833f03ce41440028eff01ca03a40738ea520aa402c715860507e21e8c2d4816b0229001603c818f20b6044405d81b507324144000906503ce025c83084d1019e001482a80f301de402c752805902e653b2002c0790006044405d81b507324144042818f20b60bd4000906503ce025c83080cf000a3a94076900b0c0a00e41f881c5043a3d440b580451b2d001604b9061000241942688267005e53ca001c09720c200048328249000a402c0018eff000208148324005812e4184000906509a201e406780bb0c0a076c03b905b000a3e6c07585df0fe61e9410c817520c503ae00082c720c901de0009065012e418401c821b07e241540778ea528b2418a01cc00120ca025c830860509a2099c06794f50f49000e04b9061000241942688079019e02ec07280e901ce3a9482a900b00b21814001800520b6101c1f882ef04361e74a85840312ad001608681db0f7a0dd42a981610bbe05ac3f987a50431000e04b906100024194073900b0c0a03940678f9b2ad2555c3d0928302fd000603c8267012e4184067800301f2402c18e800120ba001475281ad040200d43a4874b0e9e103493087a300ee3f5401c9137287a086477f85ff01d20d1c82a859507e206ac82d810105b100e600193a300723bfc07c900b00ee3f540df8f51009601e4083800120ba00140d68267012e3a9410087491002418405c859520f6417c212833d1c1a535203bc00120ba099c04b80f9000a06b475282010e92200403c9061017604440db913301d500e6000905d04ce025c07c8005035a3a9410087491002402c03c9061017607041588fd520be04440db859520f5001600080f9201601e405d80e51dfe00140e081c51faa3d44088839b036e01147068140800b000482e809720c2039477f8079000603e4805831d226e1d5420680050f7a063c9d18f9b06223f52002c09720c2039477f800120ba44dc3ad87a301de415403c800301f2402c18e86cb0d82099c06780bb1c2e416c203800507e201dc55a8217021e0dec7cd8147151100060009062800b4154805905b080e4882000c19d1d4a039477f80ef20aa01e400180f920160c74133809720c2033c05d8607007207041588fd520be534c267812d070e0e6400080051cf2414201cc19d1d4a09dc20e803884ef025c830827701f2402c03c8003063a181c0ce8ea501ca454477f431d83b2075c82d82d98f7a3e6a01cc0e51dfe01e436086cd0172385c01c803720723d44083942c84ef03e4805800300f21b2c36080bb1c2e05ac0ba810f1f35067607c900b0006025c83080bf0176017c0d6819d1f36075c8318607083a1194243817f0e9e1d4c3d18817056e0b6482f82b104ee3bfa158c1c505610b6604b9061099e0b62169ceb11fa9067602f80f9000601e408694e7033201e400180bb021a05a419b8341067e3b2497f8637274503e605f80bd01761efc77f80ed1d4a099c76780bb01da3a9400180790d961b0470b816b021e05da075c59505a501b6831831d02ed000e03c809720c2154c07c905d033a01b4752942f0e921d4c91b8801102e15848318f9b00060c2482d8fd5294604447a880eb20160b96a9b85950b5a0b4e83d905e81d7181c138913320bd01b60ce80f920ba154c03c8267012e418406780bb01ca03b477f900b0ac2418c7cd860703ae03ac7a8804500da1d6491d88370612163c7ea85370736468a036c09700da41820cec19d01da402c2b082c9a0c605d47cd419d9d4a15840bb40f98aa6025c83080f909a6133c834905f246215848338f9b05923a940bb819c8593025c83080ef034d0676833809720c202fc05e80b9033a402c73381a78d5a41520cecea502fe1d2491b8851061203ec0d3417f9d4a099c99b40f9a0c603e403c82c91d4a06740bf817702fa402c1ba8d7f1ea10b2603c80b9009210741a290e310c9067607c8ea5033a0b4a113c015028106760ce900b04ce000c8ab80b38e9e4cda001c19d2016075c2a9807904ce025c83080cf1d2a2144184836500063f5472683ef016506762a9807904ce02fc05d80bd0f7e3bfc7088749246e06747cd8309031e3f520cec07906ea04340ce822707d503e605f80bd0172416c1648eff01f2402c0768e6720aa0bbc17281e305a50c760b5817d187a3d4419f81fc85cb3a94017808104ce033c93140f9a0b607fc1728ea501de101c83182e51d4a03bc82a83f105de07641648eff04ce025c830860701f205d416940f981021a2c4aa894b01f2227a172c1d905923bfc040855300f2099c04b9061019e016401790630c0e05fc05994fd0e921d3c91b880f0f460bd41dd89d11cde3f547cd83990c410b2604b906101ca03a40738ea520aa402c1f881d910d2418a059c60702fe4cbca7e4079859202cc75282671d9e01e405981ad9d4a418c05d816b02ee05f40d68f50856308a47a840b3a0c601e4133809720c2033c05d80e501da3bfc80586070562417405981c503823d447ea822929c6417c2ca84cf081241ea059c0e51dfe025c83082b120ba418c076900b0c0e03bc82a807904ce033c89b875b0ebe1e8c40b84fb0d4a02cc35690691b4a419c0ba848f050e0b4e2b08f9a8563) (ReplayFast.packedGroup 6 0x154c0768fd50612455c3a78e110f963bfc81c8089049a32b411840ed80a6022c0828421214503a60518ea500764184831807501663e6c0758537002e4174706942f0e9248dc039860701d2402c2a9807680e7005ca178753102e1d3c3f6858f04e2154c03940a380764184831807501d600048ac804500fa402c0978607014603b401c836d197903b683190612016181c83380ed01df0a7c0d340ed92da191a051c03b20c201d420e803920ce03b414f80a306e21f22076d067034e418201cc2a5007103ae238847b08fa41748338ea501cf0a9412f40b380ea418c01d9061000202cc238847b08fa41748338ea50a8a151c0c485828167418c01d906100ea03ac8328601002e28840c480e71d4a02cc1de40eb816e38348b040e7a0be41945ec8cdb24b2519a059d0630076418423e80750a6e005c2a9856120ca1804510858f030e1fb4059900a80ef0c24a9b8fd480eb418c01d906100ea01dc073905d1c1a005c2478ea5285e1d4c40b80e904e2417ca48865520d2134c42f40e98c0e1804805906509d6450a073c48700e901de01d807700e903961848f9a80ef373423790610a6e005c24784871d4a41747068035285e45b43a5905f0f8e01b203ad06700761a9c8304073877a417a01dc0730a1601d482e807720be10540398537002e000423795331dfe00ec219880b0ea63844061c48d1d4901de039800109ba144203ac07300022d92039c00109be245c26f836d1c2e1f7c35f86cd0a4a13fc932846c80db1054219401986123f5200bc0752016005c830806d0032137c924401980ea402c00c8ea502ee418c0be8f511d8e00040b581eb020608bc13682d080db01d480580191d4a05dc831817d1ea235fc08181eb002e418400080730a0201b403b808b0afe06d203bc0c320aa01d480580191d4a05dc0f5801720c201cc280800100da394482882eb0c2e41942ff906302fa3d4476385531afe01dc77f80d100b205ac70b8fd51e6a0edc82f869304dd01b600b906100ea402c039861720ca140c2ff80c320aa0064752817720c605f47a88ec70aa635fc08181eb00ee3bfc068805902d6416c4408cb305de01b2067c1eb0461030e03a900b00323a940bb81eb002e41840b5800100e6140c280925d079e005c83080752016185c83285ff00323a940bb906302fa3d4476385531afe040c0f580771dfe034402c816b20b6220465982f500db01b4254916d1faa0edc82f407380ea402c00c8ea502ee07ac0b580010461017600a807302cd006600b906102d60a0403a900b00ba186c00c8551008a005405e4019802e41842468018817708fc7a8401980ba418c00b906100ea402c0b58001284e01f47a88019002a05c40618f9b0b1a07ac0b191271915017600b906102d60a0403a900b01763d44a138045002a017405e40bf8616414205ec13f027604242a4405d802a1c3c389823322ba04fc02e85d88177418c03a900b02e244f47cd40a7809a0aaa03bc075201601dc752906302ee05f40538f5080ef005c8308075201605ac78280430cbe0054281906300ba04fc89e8f5102e23e6a00bc01702d6000403b80431e0a197c3b5809e814f012c408826d22cd01de00b8075201602f47a892a1009654d4752807702d6000405381eb102244ec2058230817339a41564077802e01d480580011c2e01dc0b595352542130482981eb02ed029e0bb8ea4802f029c7cd801720ba01d4805906302ee05c47528f5109124562053c0a702d601d480581eb02c6007c70b816700020054039822e80ef01dc7a840a780ea402c0f5801720ba05ac00080a702c2480400c8f5120c605f4752848900f9029e05380b9017502f603b8ea481773d4403a900b03d605ac0008e17255a08bc89388e1235a322c26d90670542476c0de40b9864e01d480581eb014e005c82e816b0002014c117813b07fe0cdc44040a7a0aa005c82e816b0002029c82b8282814f005c82e801500ea402c75282a700aa418c0bb817d22ce3d4204ccea5008f11f4831401782d6000400b846f08ea11cc752906700fa0a9400e8039a0aa3be411d4017802e3a9401c8efe802f3bfc01d8099002e011c02290391ea2029c82a914906ce1d64009944e814f00ec03a900b012e029c403843b0a72418a053c0d700ea402c0b58759103a44dc27d81c30bfe3a347ea409982d6000403e848f0131028e35090688133419c03c8eff053e40e401d80990f56201c839801304b5026601d80d70235025e26984d120d2505c8324079834e419a03ac2c900ea3d440bd906280eb03dc752816b008a040c002c0150275000e00a813e800302e405d80790d82001480580991dfe0394752800102d605e408a8f51066e012c03a400181323bfc0728ea500b203a482a800120ca001480581db012e4184302800309a201e413380cf01764cdc18d87490e9e416c3d18251043a3f5418b81de8133000483280052016025c830860509a2099c06784fb1036498404c80a31ea2001480580030176070416140a3812e41840009065000a402c30284d104ce033c01b81c5273a025203bc17d20c500e69778e0a800b02ec05e80bf0f7e3bfc0768ea5005e099c0678fd31c15000e2ca8003000a3f5401c8eff0382070c8058f5101da03cc03b8051054d01de03c8595000600147ea80391dfe070c7a88107000242ac11340398002)) (q (ReplayFast.packedGroup 6 0x14c831800d0bfe005c000841d004204b4752848900fa456405181890a6e3e6c07980fb20c2100c075858f19aa20cc11185e9246e538c00c40fb825a3a942449063083a014c000807d03123e6c07980210146003407d8eff22b2402c10f8137002e385c88b811b19f60dcc30a85ed0762538c1c38fd50382390a096c0fb1dfe005c264411b890a137c000850e822b005c831847d1d9d03ee83180171792418407d8ea501ba11f4249811481f7014c01080012a66122403e84550145008620e9063001a17fc00b800101f6040c0828f9b1faa07740108eff247254cc5e49061021e03cc0a58781102e04547529159080654349f0411597924184000953320c600342ff80dd08fa00ea087c01708de122475280dd021d00860818f9b020a3f540ee808300b6007c20e9063002e000470b80f908de122424384851d4a419c83080d11c2200843a481c1246e402c0d0830920ca154c0f784eb0b6a033483482e91bb903e60818f9b020a3f540ee8109020e03ec831800d0bfe005c70b80f3029648ec8ab87a10e9e274480591591d4a384423e8481019f418483384df0cad026600685ff002e03e2049c47920c500ee25b811a805f02648304021805e005c23f8858801b024c0068001004212d4a994021804200ec0678ea500f6000a067ceff022a0082049c093019e3bfa049c03b012642cc0108ea5022b11bc00b8ece81ef0ba406640cf809600ec0498103044d024e00680210916417c067905d004211bc83180930096011477f8f1b1d49024e7cd800d004200ec04985530aaa4194270848d01ee4ef40cb40f78cba090489f846c8127024c07b80208127419c4d68f9b019e4174006802108de00ec00b80011d4a00d426f810d0e9248dc1848fd50846468c0cb81e92a6e07f48c587b707ae14440499510821b3a9400b806a819f0034242802080ef2f2477f400d80764184831800d20ba014c0678607201644ec7cd9061019e418c303900b09ea01dc83284eb021a154c9de40cf801a417483080210076033c0968f9b022a133c82f84870912023c04b82ac825b014c89d411580ee419406781150aa613ac9de4115819e043603b906503de003482e805320c2008400b8001083a121c24484eb20ce3a944d680dd019a0ba473a8fd5020a07f48c582bf0055033e01080f720c2402c070807720ca003482e8053004211bc00b8ea5022a3bfc0678e11021a065c3a981f9102e08a408dd4ff20bd04560708017000254cc087c4b720be133c6de410d81c2005c01785f680ef418426890630c02003482e8053004200ec03b900b22763e6c087810d09123a92086c46f002e0432087c55503ca005c91b88470342177c7ea85952a6d043606e8749266501de010803b00ee000c0ff8920819f00ec00b842305fe271203bc00d20ba00ec08180a2801b418c830802108de00ec00b807720ca180426880cf201600347cd90b31d4a03e6a81942e801b076c07084d10c02005c2aa80f90bca177c2ca800d1faa53dc0d0400d802e04140db84fb03e62074006905b24760f340a740f981c2201440f84fa819f418403b906509a2418c30080170002033c7cd855501f207947ea953703d2165411885df031a212c7529283285d03e603b906520c641840678f9b0aaa1344300801703c206843c087f30bbe16542cc916b20bd033e0008187019d01de03b900b03de03e40c6948681f3000403b900b01f23e6c0f79061002e3a94a1782310e9248dc40082e51faa0c242a980b281f31584763407780ee3e6c0fc94ac80ef008403b8ea501ef01ec01d800280ef05140ff803b00be065c001407586b2435a010c07500ee008482e90631d4a11e401a801700d61d2c3e3843b23ca3382010c02104f24182010d063007601dc03a919b211e06247cd805b22b2402c82e84710c0e25b407b914528ea4dbc9cf8bf520ca338c01086eb19be382482f819f079a1a3c321866707cd0086a3a9145008a385c2b293c10ece49fc01c802081ef418c03a905d08e24564805860700ee338c01d919b01ee118c01c85eb20cd03de9b785c719c649b466f407780ee0a349988e32816717cc2ca80171d4a50bc3a4880120f6417c27393bd26e217ea03bc6f100ea000483280b30f6651fc373870f0e221c9c03b8ea5008a01f40c482a301db451432440778aa64194831807520ba005c0008e17006a11e4074900b00ee1804830829102ca361a03bc01720c641942a9807520ba00d423c80e9201628842c8818710663e6c093923700ed03a63018e5729f902ce831807520ba03a4059900a81d345647638ea51f3611e42aa8cd4816701d482e8017077a417c20a84d501663a9401a847901b2019c1f487490b2a200425140b38076332403a905d031209e47cd90610aaa11c466a40758076385c03a8fd50146041c0818f9b016618c491693c10dca466c83140b3883a005c704846908ce4f8482f8553099a419418485990ef24a4425040a3802a4bfa03ac03b00a6022c0828d55002a085201dc117002e14dc01d906120c601d40598f9b01d6028c75280dd01d210740768a21026e065c5ca8ac703fe03cc2c788330fda48dc3a783091c221f2c8eb81c681e7154c2aa846509d64192076c0e9083a151c2a2803b20c2028c75280dd20c601d40598f9b01d6005c0008e170c0e1804805906509d607bc9f0846522b6) (q (ReplayFast.packedGroup 6 0x12c425b804920c23bfc03e80370386035c04a87590e3648ec0aa80e4805f11bc20f83bd000203e48b685a7005e2434830402f89e211bc001802f1bbe012422d40f988de0ef42a98e0909ca107c04784b1096e418477f80d709a203ac7cd810b0e3503ae04080031ea2005c00080fd03ca391c9f282e90ef20b54930902b201501be75280e908de0154258802e80ab382420f83bd000245b479a90ab16ca116c8308055292606f403740e988de0ef4000906308fa418488c84b10b5a3cd428640c980063d44a1894ab0ef1019600180651ea1028e0018f51037e03fc00b90630146366c75280bf20b90306000922509ba000c7a8878d0f6a030482a925d0606559a060c0031ea203fc0ea878d0356165400b80df0432418c2ff80990c06458483240bf883e0124248902e8147000c7a881d52aaa418404c80d928b21dec832945d20b902660ea80031ea203fc7cd80991d4a03643c4877b0f1a41740d58595223102660ff800303263e6c7a880ff002e0a0482e8d9b0eda48dc184855329d101d606f83d080c3415411d90608043419c83086a10d5a41a482a829f1f3e1a42002c001000a107401080490912116c9d783bd2a1a170c0304021800a1074830802108ca032403a805d20cd01d600280210cea4eba010d0611d4a03740018f510062005c237848700ce419c3a4874f246e1e8c010805d935a000435686a120aa09fc8344021a0c617fc0018f51003241942018df303d63e6a00cc0031ea2005c0fc81ef03ea3e6c8058fd5037e555a006d42f1bc209c2002c0031ea2417401f906120c614e423880051f3603f400c900b0806075c27591f9037e3f540fa800c8033000c7a8905d20c2418c23885390bfe005c0108019000a3e6c82e906120c611c40018f510a720ef4662855520ca32ec30984c28033006482e906120c611c40018f510a72005c50e848f20ce1c0c2f58a40800b000c7a8905d20c614e400b8e17000a07ac039914b0316228c02e4073a0ba4184831847100063d4429c85ff002e0086752942f00e61d4c24b881704e2069482f400d8bfa16542d68f0120bd0016201900b20ba4184831847100063d4429c8005033200345628019891e363a006c1f900063d4400081c5037e3bfc7ea804301421a24a2b84c2800b000c7a8801727ce270c0df8fd480070004006801920ba000c7cd8103000a418401090b31d4a045404c8eff09a2133c044804b24725354832905f227604f42b0842504c60302010c5c110da15247068ec7080607e485e4005803241740068e1709be001401085c110da152435f86cd29d62ebc752846f006a0432010c0031f36040c00c905d20c642cc752847900a602fc805400589be000c7cd81030032003470b8005004211948ad886d0aba42cc03a9067135a028a03ac01900063e6c006846510da157423381031c2e195c32980750c91008600c800d084e386c01040cf8d823802002c74b0f8e006482e846f091a3a9401a8005082610d2002c48b20ce26b424680031f36040c70b80050d9a1b04051c9eb055500162468ea50002003428195331dfe03442459067135a01643a787a30e92137c0018f9b0bfe005c002900b13a23f5492c862108020ba40679065014639c42d7905e819f158498587330dda1502051c0031f36003408181f11026496428192bf0b61001626f81eb1d8e0b2c6bf81870c2e186c30e81a90ac60f6c1be400380324174831800d0bfe005c0008005004e04147ea80a300063a9401a80cf20c204343a4874f246e1e8c18481a101e6419428186172a66402c4e88efe819f000c7528005020a3f5400c905d002e385c04c942f09a61d2483492370b6a154c1844003800a003400c81091c36000c067807b0002003400c81091c36000c0c6840309d6041401380f908ca3bfc79a82592a65033e00680050212028c08380271c2e137c24691170cae449c83385eb19d5028e0848107004e006482e90631c2e11bc2388477019d001600c905d20c60034002847108f211dc8308ea520ce011400a81410b8221b42a485292a0100160a28019001a385c0518fd5000a03a47528045002a04ec0a085c110da152435f86cd29d6100c275807b175d03a6805801920ba418c00685ff002e000402f8053032e1d3c3d189d11dfe022402592392a6604f4391813a800b006482e800d0002385c07490650c3207bc30b861320c20014752811501323bfc26992392a6641a41e28d9f04065354257836e800b01140c6800481d3028c7ea9063001a17fc00b855503421e048ab88210e9e163c29b80bf1d4a063400140bf8032417400680170002385ca178e1120c23bfc30e92392a660f14a6a40a380b6006482e906301d641942aa81e501d254dc0fe8e0d0146063475280bf20c2134404c40bf83fa0064a9b8e0d01460634752800d070e16540008e1709be0b5405f8141074e44aa05fc2e9001a17fc00b804b00a23bfc81c80811c2203443a493990f72136471f80bf20d103a6075906503ca418c2aa801920ba00342ff80172016100c07d8ea5006a014c07487490e9e48dc3d1814f0b520d941f7811e81f701142468cd510da089a075c145003200340fa91330bc6428ca71905f1c36165405180eb032e011411340eb8032417400685ff0c2e0634830828b1d49028e09f813d00a24552029c03529f9008600a820a8033) (ReplayFast.packedGroup 6 0x200439b84a3025616540df8095a4b23f52047c42f20c611c423b9061011e419a029c00520be021c831803b20b6076417e804d1d4a10bc0018f5100a611c423b906120ce023c77f80d329564bea047c46f20b6418c83281ff000612fc78282a50aa2064c82a84070ac237041f886790599014e002905f010e418c01d905b03b20bf40268ea5085e014c06f9055054a0a7c3254079800a417c20a80030175014e002905f010e076417e841500063d4429c803f248a201c219404d80b211e406c91e100a500ee831800520be000c7a8804d20ba00fc29c841500763a9423c8f5900a500ee0018f5120c6013482e853920ca005c000803b20d2370c6e98eff011636fc07f8fd48077000c7a8804d20ba00fc83281fb000200ec2708e5120a207fc17b80791baa022c0448fd5123a3bfc449852280f3001482f905120ba415403c82a3207238dc3e18419103101e682a86a320cd0136832800100760134752807920ce26b46e98dd520d21a8c82a4079892207ec00084e11ca2414415182a52072415411e80031ea200046ba8d731dfd013683281fb000200ec2708e5120a2418c002905f010e000c7a8801701b2013411a90691196517417b855327ae3e6a026c0d900063d44018803b20c653f43a5926117921d7477f403ba0c64194002905f00063d4400b800120c2003c07086071dfe02246e9906900f23a94018800d08fa53f482e87490ea61a9402787b9102e415401d8e6d009a414481c823d29f501e68329061001e3bfc00080891ba641a403c82a50d42419a03cc00f1dfe419483080010112374c1234073a0c6000c23784711e0a417402ac0b70325003e0018f51038a003a01cd291078641ea017c9ad00021ab4350905509d241a2012c0c720c23a9406e8059000202e482d81e3055a025c92e94ed20a100160128eff00aa010c01c9065005e3f5483180031ea2005c00080a1096a12dc756906120ba11c4300853900e6163c2c985530aaa1bc40028f9b062644f40df900a80e71804268847100063d4407f8017106a20cc41b91f7246e20746cd8df309f606fc7cd80e320160e2c82a4055807241940128eff0932025402a80988073000c7a8802f1faa03fc0128eff20c6000470b808f096a12dc25c906120ba028c01c8ea501ba1da40df900b03de414c0ca856100e602ca01cc08f004a3bfc25b84b5084a01e4830864b091e00e203cc08f004a3bfc25a906124060a8c03c40a3804a3bfc04784b720ba12d48308001013e000c7a890630a7200fc238801700863a94160942e811f023c00e93808133029c830408f804a3bfc00080a0805f00bc9ba906480f74b94828402f811e009477f8499005e418402a906300063d4400b865f096e4174756853908e22b1403d89c2811f009477f8499005e418402a90630c0213440018f510cbe12dc82e803f0a7211c404784fb103a201c21d408f805e418483180251dfe126402a865f096e417423880031ea200fc6d6860109a2066c00b80ab01520384071900b20aa040c16792031f36414481c8555047a10f429081cc80ab3a9406e8094805f009477f84990002385c25a802f20ca01542d3865f21b63a9404a80db01b24154805840505b644ac8c54055804a514c77f402f8b5a514a012d06300063d4401b80252016034c0e280fb001e41940178fd50b5a446482e853928ae3e6c0b685ff1d9900be012900b01f641940018f51038a003c83180ff03aa02640fc802f0ee2554c051905d0f3e446490c830e805f1e8406040258932009407c90651d4a418c01793751fa900be06880031ea2070c3bd8055005e4172012c025091a03bc8b54025804a1394048906300063d44830800f03863f540f481031f36023c05f90651d6a16b468e85f8817f035c268855501d5023e21284e5077a456c0479133024e06da047c42509ca456c1de811326ea1592012c425011e000c7a88e17017e1224024800f077a38240e18fd50e3618c40128111086d04163ab9064820707a4a2b914b227a042c4098dea81f7000c7a8803720c6005c06981db038a180c6e240ef80063d448318e17000227d4258905d0a7212cc21284e522b60ef424c801701de41940938e730a2617fc07c80fb2032402a07dc10b03e244ac30e818b2a4206a207ccea501a20252077c59500063d4400b85610b5a3e6c7ea81dd161d029e25a94af0916123475280db014e415204ad06320be000c7a88ea50062005c04a906108fa180426880e99b76019a072c0031ea207ac0f882d3201502568318ea5002e4afc25a84b11dfe417423c8ece80231204831400f812a003c83082a301c9003e81c80031ea20044007906101ae00dc6da40959d4a005c6db40118022000c7a88037002e025401780e910b23a92074d061002202542448e090cea0dc4072c0ef20cd0256831801120c2035c0018f51006e005c04a87590ee204ac0728ea501d2039e23d80e720cd03a6008801700063d4401b906120c6417c0728ea501ae02543af8817099e13ec3009065083a12249f093311595039623e88588023418482e801100df11c48314011a0c2417400b80031ea2418c89b87590ee2035c29c8d9b0022525202ac0031ea200dc00b8858805f11bc0018e09005e03a48318ea5017e418433a847b20cd00be23783bd0aa6382420f808f00063d4400b800120ca00bc7ea805500de)))) (q (q (ReplayFast.packedGroup 6 0x14ea014c02320ba006483086ad01e9008e00e8019001e3bfc00490610c0a001482f84d503b6000c7a88017082a0034752806f002a00fc21780e109f6207440f88070f4610cc10c812505ae2e5200ec0090032418430280e1000a417c26a80031ea211bc00e905d007e105427d881d100e5154831401d8032003c77f800920c21814000810f0f590066011800520be006482e800909aa076c04380031ea2418c0268ea500523f5401b85950076496400e403b800a417c043801920ba002426a81db004601340614037800a417c043801920ba002426a81db0046418c0268ea5091a418c0018f51000a417c004801920ba00a47ea808709aa076c011804d1d4a105400e80370f06541442440378aa638d426f8da908d6109c71e8620805303fc0df85992aa640746d140238032417400485c7000a417c0018f5100020ba401b855300523a9424684df1b5211ac0118427019a418c00e8f03266214e40f88fd50b72166468b8d2680530ba4004802900a611bc0018f510002137c245906320ce37cc4d68f9b00760332029c01900be014a01dc00520be07c4a3380e4806f02bc00c80371d4a00ec029cea520ba00240ff80031ea2005c83181990c0614e423c8a211786287201dc0031ea2006482e803f0012005c23780670e9e1fb483186031c9d00de24680371f36000c7a8803b01fe3f540f8806d0c4100ee01b8f9b0076415414f9039016202bc00c905d0012076c002905f00063d4400b800100a6414417a82f7047a416c834873906ee18443d1808b011217fc773821880a700dc7cd803b20aa0ba4046805320d20bf482d81f71b21014e002905f001213540018f51252618440f885ff1faa06fc1ce403b80020bbc17582f120b64144834808d06ed00de002905f0032417420a80031ea2002426a94310ef24a44002849f20bd00a68ab874f00c900660148f9b00063d44029943124761e8400c8017007602bcaab85ff006e11bc0648eff097a142a01dc00900523e6c02980031ea203f4002905f09aa076c04380170076391a014c01900523a9402a8fd5011607c402d906280db022c00082e9019a138c83482fd05ee055c82d405b80b2001482f800909aa076c04380170002180c26f80f7087d015675280031ea2001482f8213001100a600c800520be002426a80031ea2418c301805300520e847ea4029809200dc23780090b8e001470b808b03e2042c26f841d119644848ad802b15021574a1686750051014e2a988ca806f418c00c800903b6005c3018037043200ee0698076806f1e7c930803b00063d4400481db0032180c01b912d1d4900ee0018f5120563bfa01bc03129fa4a1415b401980063d440e28076801307fc002905f00063d4483290630012133c26b906120d2006401b8ea5006253f43a492370076417424280b7083a3e6c0799430807707fc832800520be0024267906109ae41a400c906300063d4401b8ea5006253f43a587c70a7201b201bc1ff20ca001482f8009099e418426b90690032418c0018f51091a00ec82e8539003a07e42b08dc11b520a1c89f80271e06419c66684db02d100760018f5120c614e40ff80171f36064c07e8f051b7e3bfa00cd0630006000423782351d4a00ec82e847720ce0a1c77c8561003a064c03e4009a0c641940ff803720d2002411a8ea50032418400780731dfd006601b906920c6002411a8ea508de41940ff80030032417401dc0550501006601b906920c6002411a8ea508de00ec832847720ce023c1438eff0aa615840648f9a801300dc834803b20b607648319065000a417c04380031ea200040048ea500620364a7e80a70e961d3c17782f524c21e8c82a820300a600640fa8eff0c0e3f541679061037e1dec6c1905c801300dc834803b20b6418c83281ff000a417c0018f51000201e4004807505ea080c0fa81f91faa064c07f81bf00b60a0482e84152aa608fc405877480b7000c7a89065006e41a4000803b20b601e4004807505ea080c0fa8fd5037e03fc0ec906303fe418400791f91dfe026482e4009a0c641940ff80031ea2016c0048f9b0142003c77f809920ba14e404b40a180b63e6c2b0906300063d44a2e848d1b524174781853912d101e607080d301be418477f9055054a0a7c5e4864a80eb419401b906909de00ec82d81d920c6001482f808700063d4400092fb254a498439e80531dfe022403a81bf1faa07d406683050e16415203ac1d9000a417c043880f0f3a491440380171b3a01d46d285ff20aa4184308849100f24172029c00302a500de01d905b03b2418c83281ff000a417c04380031ea20bf4029905d01423bfc01b80d3001e02a40538ea501460a02053c059014d02a60018f5101423bfc0e280d300a6417401d905b05fa07648319065000a417c043846f01523a9402c92450f1202dc7cd40a988de028477f800f0006014c82e906503fe0004024807d014751740c940a180a64174831906503fe028c0548ea500e60282054c00108fa529c83040a38076416c17e81d920c6001482f808700063d440518ea500b200c406c80a7a3c253f2051c05320ba41940ff8003013102865e490608133122405b869a80a700ec82d82fd03b2418c002905f010e000c7a880170a720134752805300b600247cd8dbf1dfe023c04bc00520be10540018f51007e005c21988031012) (q (ReplayFast.packedGroup 6 0x164681943519f101663439383111e20f414988910ffe174488182f3190e0ee45ea40558ba21b7402a8059197e1a1c9368e191986014463b40598072343202acad300722b0a029c6dd0ae2113c37940398ade00e2028c67f2281013626d86f4809317ac37a4047839210b2021c741037900fe1e49372807b147c2eb85db082100ee38787b2807313dc2c2403583764642019c44d09f900c61b8803c8043531c0104019a98e14aa009c44d0b9d003e08e932280032fe42cb800119d6003c595950d08a610bc26d831910ea20943e88ccb25862b22007cb2b04d606f4675400197f200043188597006242fc34880390c960064007829d1d8242dc82080db008201a43a587c7086a105470490c0801f18c40098033001e410417d8c9d1e2a02247828043032100ce7518ecb1d520bec02087b10f8e10d420a8e091da1004e06d801320da40ec02080690e961f1c21a84151c1241d2009c2ed0066412401a801328a100ce019832b05f5006631886670d7a426414d950f22120ecc00c831906be21fc9158c84803333bc64180191ad100e6318859704d618f434890bf21a2136c59640018c92190c33a82a1052e0a8c85f869100023b0484c90b7006a514417680138e921d2c90d87c704fa004c21a40318b2e00c201bc257022e00da018cceb00622b2201bc3710ce500c661f8ced0bd64ee49398257022e04941b88673199500be1358057037900a61078334804f136c962402586464af4135946a804711246e685031c3610aca96852724724a8413940218b8a20ea00fd2110e55007622685c11bde014405e40198db63c7200bc01f0199004641184530b8a04d41b68443253a027c95a8360801b012c94b40099dd6242a002c41705c1000e2e181bc8003005c0078ea5000211bc0018f510062003482e848520c203740338753102e001482f84cf090e419c8318009201613ec300906503de00ba006c00108de000c7a8800f1d4a00c400b83f500063d448318539001e3a94002905f082a0004018846f1ea500060078ea500024174049800d002e000c0008df11ea241748318539143a003c0ca815513a6001482f801120ca135420a8ea5006210cc4018801094639542ca81b71fa90046006800120ba003c75280031ea2005c2b0855b032a418c2a6853908f22872006c0092016003483080190022041200cc00120ba003c0498ea48023000c7a8800f1d4a00c400b806b000a417c26a801108ca009c000905d082a002480587491002128c72a85951e5a3f52006c00520be000482e800f1d4a005c23a942f001a1d243a585ff100200e483d814d20c90046000905d001e3a94002905f002e137c275906120ca11d4a17800d19aa1d242e482368003003c752841d0002154c465846520c21334275906520c611f400e400180324184002905f002248c483484d7001e3a94831847d0002419400ec601003900060078023004200248058003000207bc2b081950461008e00c9061001e3a940238cd480430064830800520be0044918906909ae17fc0078ea5008e007200cc00109be143c00080251dfe232c26f800520be0044918906909ae000c7a884bb00323e6c05b855d20ca16c428985ff012a03fc0e1839c803300040128eff09be001482f8011246241a426b802100324192010c00f1d4a03440018f510062005c0f280eb27ca3f543bc81c310e100460078ea50002419c010906100463e6c0128eff0022000c7a880fd20ce26b40078ea5002e38443a492370296528c0f2905b20ca37541564025897a3982011d12109be419c4d6841d00063d440078ea500620024805800520be021c00b800103d602dc165906505d21354011905b03ce0094949905501b648ca012c63127d1008e26f9067135a003c00480b9201500868338009201600847cd81eb00b9008600b800f1d4a419c23f80031ea200c406e80670e9248dc94184f1135a0024805800127ca0c240f28fd520ca13ac01282d4801f003c011802124620a94030400fa0c6008c830800520be000c7a8905d007e105423885390866003c4014023891a00248058e170046232c89080490502062c094867520ce4c544d684370eae51d2011d063091a137c004900b000a000c7a8801720ba14e40118f9b03d6062c89e8dc91e0a2f0c1c18eff138649640e18fd48047418c82e848d000a417c20a80031ea214e401f843900063d44004900b100648dc6f98104803b000c7a8801700620374074401980121d5c805400f900253ba004c0190046417400e800920c218142e381ff001e016475290630806039c4b5400f80120064830860501c2001482f84d503b6021c0018f51002e00a492292fb1b3a48ec92981bf1faa0064011905d20c210740078f9b006e1a74834400f800200640078eff00464174027809f0112042c92c8621005606cc1c38397047201ea014c019001e3bfc011905d009e007404480090b8e000470b82e900523e6c026906905e200ec82a404d883a1f2491884ed267a1bac32d80cd0d7215749aa86cf139e056c7cf834504960d22014c019001e3bfc011905d00063d440149055007641a401b87790f5241c4901905103a640e201bc0031ea2008c82e801d006d00ee1748019001e3bfc011905d009e000470b82fd05ee416c8288e6d059e13041fe83288053006483086a5005241a201bd4310aa6) (ReplayFast.packedGroup 6 0x54941f94003a90618a414a8002800f001c396405d800e1d9202dc00723c501661b28000809f187c091854a80970c341808406809304941c2403b9aa22bc496c8d24806317ac37a88750fa24abc6314027962629aca588fb3024a095c08b8b392a2e06f2006c26b0061002609283571a7e49ba003c007001a0fbc08f807f010602144d9802710ea1e543e887e3072224ec383833f007623c400a81b90012234c4c387fb002652e44d1898f0c3e00cc71d834f12de0f744d5403b800e06f413588f0801b001c01d800d009100ee00386d300be001c36986d9125200ec00386d51356256c256893a8077020c042886704ae001c36a83711355003647883cb10ea1e54041808111a624e40e78117130e00844bc400981061e5404081b91272234a003c04b0012001c4724009800e002400a88dc80130024003804b069600ec476820f009e2264119811d0106020477a8fc9001a3cfa027c009000e00ec47687fb0f321ff4107804f11be260447b404f935e001c004803b11da1fec3c987e1223a238c3cc87fd0f3621741078af7067e0fdc47383b309ee36c4307856f11d100ee4d7801f8cfe1c0a004c8b1000f00244d78083010e020400f804f133e23644d4800713121fac422879b1272073c4888117075e033c1ae4007935e007c02789a90e4a2364004899f0076020c04380810b82001c4c9851f0b42073442281ff0f36073c08b805c809f007c00489af0096020c04388d3009e255c4ca80591a56016c3cb87930fba460c2d1859f0b42446c4c685c70d621adc37380130aca247c0a28de680b7007c02788d30106020400481cf022e0164695802112ed01664ca804b0106021c04085370fd6016c422879b1272073c1da81b8809f26bc3928009009e020c04389990fd6168c2cf8987131e171c00983f8809f21143f489af0e4a00ec0258083010a256c1c8893b0752444c4bc401f91a6012c00489af00fe020c0438081002a01844cf896312221fec10787970f261e640e6917d230601643fe85170a36147c2cf83a91312264c2e386e700261594494925903a2464497583fb115a045c12b83151be20554173841d009e007a030c0090106021c03087fb0f26460c6c98998801300244d9405f802a2442004c05f0012234c041808500c21fec3c987e1072224ea030c04b12b50026025805f135e00ec0418081010a234c49d895b13460e441dc91270fce1fa44c7879911221b7439085c712f202940dc89390012261a02fc9790096256c4d785bf00760ea4729805f0a5a268c4c785d10dba019202fc06100be171c4d785bf00760ea4729806480bf26bc2df803b0752394c02f806100cb234c4d1820f0ff61e4c3cd8799220e21743fe871d24a21832030c6db0dbe26ac4d7807f018a248a02fc5bf135e00ec1d48e5311a6268c10787fb0ba21e5c3c9879b131e1f74883885d0dce017c4b784f70072183c454857b1b56049c4c38923028a13cc6f481b880bf11844d58fdf15ee248a02ec5c111822f0c6b68bc92232188c2f182b480b7020c043808512ae26546348d2b230e0e4202cc083010a1f8402c8951133e0e4449940598fc2460c0418087010a364c2d08d81128d012e02889ae80774c646f1402b802654641ad4007800e1c5200fc02b068a5262009c6770016004c003852504d600ec22c8cd100b21c542a7804b003d0166009870f0b8a00bc688403b800e09ac171805900163a3c319852526220eac13d401380261c243d940138076016400385251d1e4c4431f82e30025016636591eb0686016404486c703d901661a0833f000e114201dc03b0565015659d930313ad014e2f18535252e152a01cc58909ee1a12016c5692361008e029802d0046115467e40238aea00e4029802d004633042218b2a8047008c4bd80331665008e224802280a74edc01c802d0d5204ca01cc363002a17ac01c811705be0154029825700850156016812f132243c2029c6d70c9e06e201cc0530072341a029c5870ae23354a8b8cfc8073545c16f402d849e4ecc38f802d007215e4455803313ad00e64c88033168100b6511857919a9008e5e1802d004500a6014803900a619f470a86bd0e01014e014803924ca0fb46b4868705261a4493283ed1ad21a1c2e885530bfe014c2f990ce80a704e469a40398052014c1dc83c907da174402a84f7007215bc1ec860910aa1f4441f92e900b209b402d81b928464774957811704ae208ca498d3080b71f440dc942323ba2d4c69a81170041016665a895d196232940628bee80ab00a402983b907920fb42e886dd00aa222c38e8c8117f233acab190be80ab00a402983b907da1f4441f92e900aa508c8ee92af022e095c774805918f1015601480530772016a029c5d10dba4ac4445888f0fa21f8c41e8053264e0abc71284f700aa016e02d801516fd016e13681b880ab51040df91dc80a74ac4447883d094a22443ff888b04121f441f685670ade288c2f7805304da015402cccc7199a17c459440558292114c12b8e0d255e2e4a029cc7d027231e2014c02900b2014c647897d00a9014e02c805305e6016c67a91031c4e323202dc05900b60bcc02e92b111221ffc88185ef190d017617983c907722ff43418c8680b7174436e856700b62154445929e80b7209443c917280b30fb468840538d0e4e0c445888d107e21dc97480530526))) (q (ReplayFast.packedGroup 6 0x1b84122403b8072543413581bd001a00bc387828e80730f2c01d804b007100ee59d83cb1666015435480010b0200e41e54017801a005a01cc5eb083500c66b793971a91009e0168000804b36e48ee819b0f9e1d1c2d94023824a36e2004cc2518e20f246b740038006002200fc12102323e5a00ed5230725005e13580098086047c0de80010012007400b800b1675007600080150bd60dc4004804510fa20f4439910704d2308c08f83ef037234c46058d3715c626143c388d724da016451f8c570766079c1e683a506a234ac27b948b0c1e3974106805a80130dc461185eb00021604379887d107a21cc883811f07de00540dc8573152a2c1457f88d1045a3ecc01f80591f3a4b345eb83b303ce0f341d2835115f213dca45860f1cba037c02d4005800a007400f8009169500760048005003a1c946ad401d804a002402b8d028013008c578801d1a4a136c1e580050ae600242c08257000217840de4023804e047a00ec02317f6008c0de8265003a00145158975009d008e598801d08aa275200ec005002a05ac0188001004600e41a6801d037900e601183cb00724c0c678403995e20f2c02f803b000a008c0188d5d0002081c981931f180e112c0018d1d10ea024495440238062000400280270072008c2f08b1e8047008c01880391ab60004002867d28d21ba4589402380a2081c0188001000a356c8e78d5d002a4c7c1df802280a329ac01cc031000200146ad87250cfa09ac70240378ed60002018c031007200dc1358b4a806f00c401c80370e82340a01ccaf10072047469f858d0076081c7cb88f924f61bdc3c3941b28320bbc43a887310fa0cc41998795105a1e140c1818503020d9c03181e3038e06bc3c68791245248ec312805d02a20f4c2ee8f928077009c6524039802a00c45df80370072045c00a8b0d0042032a01cc01515e2009c5c2820700622efc69f858d0dee21fc3ff88750f2a072c01c93d31ab900e60cd801516e635740138015170a34fc37b887f0ffe0fdc1d9928b16c23c34586403795e200c400a816b004e05bc01b8b85177e2eac1038d3f0b1a1d0c37b8d5d10ea21f4607928b0f2a1e140e5818103ba04049fe81ae806f00c46ad858d15e217ac2b98d24806300148938031004e11bc0b58143000900c613a8004804b19fc3818004804702b45dd4005804e32946ae8005002a29ec0118b731aa2083c1dc80ad177654345864005804635445788d5d041e00940188c651632001496c83ed17b6314c0098c5c80630ee4282803105c22d2c01b8d02806317ac6ad4025841e318c19783b900d2141406a873f024a095ca498a4f1a46052467f402380722d140118031051a19fc135950d247e4c6c0128130807300540dc8d5d00722bc40188027194a0cb410783bf261a1cfc3fa8257220e524c24e92768073008c60b4031804e008c08f8d5a800b0efc107800480472bc40138ca51aa200c46ae803900460ecc6ad833f1e124964374837e80470e8c107833f0e0e0fdc05687f5220e356c6ab92b1004619c4318856b1a7500e61078b4b11d600e41d980ad04c22d1a01cc6e9067e1bfc38882a906fd00c66a88015169206e46ae83ed1a76004c01d40279692009c01880390e520f5442d4031807200540058b9f00a2356c01c800b037a095c6ae86d3006100e601c8d5080c31ca442d4039804e00e419f83d525be49646fa80511ab635741f68d3a807301446ad83cb004e136c6ae80392772095c0de9273022e17fc7748060807300e40288d5b1aba0fb462e4039879617fc0288d5b1aba1b4c035800122f2171c01d802700a2356c001887d107a004c7db8a6b00722752035c02700c2004c849406180a200ec6ad405f823a048456e40498db61dcc6b4857b24ca000201bc117024a0084693402780a2356c00a81b9004e032c01b8027001600ea01bc0270bd62fec0de8257002a2e7ca588bfe804f005401b8027161a2c4c5358b39065a4c0c02489d5166219bc3558000804f009c000866f00be005c5898a6b09962ce2013c5eb004e017a01bc0150bd62c4c01b8b0c80b319a4484402589124eba000c025000201ac00a8059172d0006035801506ca01841308001120101ae030806b12fa32046768bf900d60184036949304ae01bc00a8b0880df465434f8da680db5434035c02519cd013e2e0804e804b2cac035802500c101ae1e5806b165601b43e8806119822fe4564923f2886114c665406d911601ac6768bf91fbe3202035c36500020f2a034d1f105f22242030cceb00c22cac1e58cc10016016408f4037a96200dc7d94061965633ac00a897119c23304564806106aa332a033c2bd04ca0842032c8f51e2e00e2030d2d90371005e2c0801680bf0054586404d984a35242998e2880972d342be8b3a808b000c3a2402384ca0952005c5c3001626d2001c4db0006008c37c400380065464001801309b64b1459b40178b0e34aa001c017009a1b5426d86f9258a000c6998581001a33a2001c00309b61be4962804508c2057c162404589b61be496286f108c24dba00bc04d0daa136c9628b5109b61be49628b3f0b02118459740038006136c37c804d0daa4b14378936f08c2198a001c4db258a013436a86f90006199423082c480071ca402686d10456056449594832a76011402f804b052a000c14c946f01e2088400b814080bf) (q (ReplayFast.packedGroup 5 0xbc00583bf008a00d48be94430795000e018800d005200641e585c30b2a0024017800b0036003c01380031e1a0f7c1f08507008a45f441383572582095c2178007050a130c020914d260e02b2022c00b111a39aca868040800700d42e1851b0b2a0024017800b0336496400180450b3a171c0238797111a072c735804302be0102013c00f07520cfc2ca83b3073e066c92c80271bea005a023d17d104e0d5c9608257085e03b2022c595108221148be88270f360d5c960893904ae10bc04880072539009e00585d70fa639644208039104e49940134031806a00a40058009005e0ee40d180230795000e00180308087000c5314041800635a201fc003048500ee00185328073000c05a40378006489a01ac003160500be0018cb48053000c69a402580063092010c0031ac5006e00189b0802f000c6a4400d800631c2005c0031add0026001801f0016000c00480051606005c0068c71003e35bc33b8d35008e0f2a00bc003003e005c005cd630016006200bc0031606003463880091ade17fc01480171a9100360018009000a003469a851b004a35bc383801f0032317c9138d63002a06e40108365075a26c48c88035009a1f3c8f2801b0d9a1b04365845d23f60b72006c0030e0e007c00c8c5f1ac62c0c0108365002a110c00640258006344400a81b9001e007a010c003002a06e40048005003e35bc61292df07aa066c0108a63160600940308d62804b04741c4402180060f54004801f075a557c1a884ad0c89006e8c191072682467a007c003022e008429940098006007c1d682b91ac600244d88d110b7e1dac8ec826b257a5434298809b013a001c15e80b50d22431c89a8750801b000c61281b914c6019401b40098006007c1d68d6f136231c40178d35160600540dc85331a220ae425385bf003600346b1852d284601243ea80250f320ecc00490e327d636c46aa8a63027e05740cd800e805f000c00f8c711ade2c0c0178d63005235240098677184a000413681b900ca298c22a8d10805f007c2de87051369007e0018b528033000c68840178006358c002800109ee35bc1c38b030346103c61280150372011c1908d3514c63edc03891291fd500360018d6f1ac600a46a44007888a10a2001c00300322ccc0658019000700e40068003000e0004017858d002a005c09f950d0d2209a47c14007802e0054967400380720034000802f0b1a09ac0018875104a1f442f583cb0242094c00f8353279a1adc199853f008210c412d87a711a2001a017c017147e00e400685eb0002005c1e582531391005e01c8015001a09ac0178017037a1c24a60803b0dde089431591df23d6) (ReplayFast.packedGroup 4 0xc00386bd00020024002858b1c2a2cca000cbe500010026a3f8000800f1c040004005a6620002001c67f0003007c0018009000200ac00b4001806a0024017800b0dba0014000800d07721c8444882f90795000600180010b7a149c00f800900362c5c3958015001e0074003943b00a60f02007c3a9001d00162a98003000216f4293801f0036171c01f80050752001c007c455009e14d403340078006000400a8288800b000c00085c72156066c1e5800b001200bc00683b90002007c0018db9001e12aa000c00b000a000c004801f000e00ac00b801b006600040098041007a010c00880188027543400f4007803e000c004802f0016008401b8035041e47a40128013002e0cd4006870707521cac6ed80188007007c0018005001200bc005800700321cac2df8027162e0ee400640078032000c00285bb000e006c011800d067e009c1d98f0d04ba06c415d8507060e06cc22b849a804f00a4022917d104e210c00a81b900764b041a98357085e1ad435982570c960a14333804100721942011c3cb0016002401783b9006a00640018005005200ec17c80230a0a20ac448819b03fe3cd400b86dd005a1c849dd8000800f001c01440038006002400f872b00ae0062001c01f0052000c003c0250012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38531 : (runProg 6 (evenMask 217) (s38531,get4 s38531 0) p38531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s38531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7393 u108 108),(R u1 Z3 1)⟩,⟨Z759,Z4816,Z759,Z759⟩,⟨Z1641,(R Z5457 u38 38),Z1641,Z1641⟩,⟨Z2459,Z6352,Z2459,Z2459⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R (R (R Z7648 u28 28) u92 92) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),(R (R (R Z4948 u53 53) u78 78) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1838,(R (R Z5594 u53 53) u117 117),Z1838,Z1838⟩,⟨(R u114 (R u84 Z2708 84) 114),Z6733,(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨(R u1 Z398 1),Z4268,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R (R Z5050 u78 78) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R (R (R Z5728 u38 38) u53 53) u117 117),Z2061,Z2061⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),Z6965,(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R Z569 u28 28),Z4560,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1391 u92 92),(R Z5341 u38 38),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2256,(R (R Z5992 u28 28) u92 92),Z2256,Z2256⟩,⟨Z3430,(R Z7168 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R (R Z7450 u28 28) u92 92),(R u65 Z29 65)⟩,⟨Z790,Z4842,Z790,Z790⟩,⟨(R u65 Z1694 65),(R (R Z5499 u53 53) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u108 108),(R Z6436 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R Z295 u78 78),Z4004,(R Z7719 u108 108),(R Z295 u78 78)⟩,⟨(R u84 Z1009 84),(R Z4969 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5623,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u56 Z2884 56),(R Z6789 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z456,Z4344,Z456,Z456⟩,⟨(R u84 Z1213 84),(R Z5240 u22 22),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2100 57),Z5761,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7026,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z606,(R Z4648 u127 127),Z606,Z606⟩,⟨Z1497,(R Z5366 u38 38),Z1497,Z1497⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6064 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3471,(R Z7234 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R (R Z7530 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),Z4866,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1741 114),Z5530,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2602 114),Z6516,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4072 u78 78),(R (R Z7758 u28 28) u92 92),(R u71 Z324 71)⟩,⟨Z1070,(R (R Z4990 u78 78) u127 127),Z1070,Z1070⟩,⟨Z1968,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2957 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4415,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1276 121),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5798 u53 53) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3335,Z7073,Z3335,Z3335⟩⟩,⟨⟨Z654,(R Z4739 u78 78),Z654,Z654⟩,⟨Z1562,(R Z5396 u127 127),Z1562,Z1562⟩,⟨(R u126 Z2386 126),Z6184,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,Z7282,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z156,Z3789,(R (R Z7592 u28 28) u92 92),Z156⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4897 u127 127),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u99 Z1799 99),Z5559,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2658 99),Z6592,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4196 u22 22),(R Z7791 u108 108),(R u7 Z343 7)⟩,⟨(R Z1125 u118 118),(R Z5016 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),(R (R Z5689 u53 53) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R (R Z6907 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z540 u67 67),Z4464,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1339 u122 122),Z5319,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u99 Z2233 99),(R Z5846 u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3382,(R Z7124 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4789,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,Z5429,Z1591,Z1591⟩,⟨Z2424,Z6260,Z2424,Z2424⟩,⟨Z3589,(R Z7339 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7407 u108 108),(R u1 Z9 1)⟩,⟨Z771,Z4824,Z771,Z771⟩,⟨(R Z1654 u92 92),Z5466,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6368,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R Z7674 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R Z4953 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1848 99),(R Z5600 u38 38),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2831 56),Z6748,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4297 u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5196 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R Z5736 u38 38),Z2074,Z2074⟩,⟨(R u126 Z3195 126),Z6986,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z574,(R Z4587 u127 127),Z574,Z574⟩,⟨Z1461,Z5347,Z1461,Z1461⟩,⟨Z2260,(R Z6016 u108 108),Z2260,Z2260⟩,⟨Z3441,Z7182,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R Z7464 u108 108),(R u65 Z33 65)⟩,⟨Z802,(R Z4849 u38 38),Z802,Z802⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5508 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2506 u108 108),Z6452,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4035 u53 53) u117 117),(R Z7729 u108 108),(R u7 Z302 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R (R Z4975 u53 53) u78 78) u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1919,(R Z5631 u127 127),Z1919,Z1919⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6817,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z461,(R Z4367 u127 127),Z461,Z461⟩,⟨(R Z1232 u120 120),(R Z5248 u22 22),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2117 121),(R Z5767 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),Z7037,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,(R Z4671 u127 127),Z620,Z620⟩,⟨(R u126 Z1535 126),Z5373,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,Z6092,Z2332,Z2332⟩,⟨Z3489,(R (R Z7248 u28 28) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,Z7545,(R u65 Z65 65)⟩,⟨(R u65 Z843 65),Z4874,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1749,(R Z5535 u38 38),Z1749,Z1749⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6532,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4091 u78 78),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u71 Z331 71)⟩,⟨(R Z1075 u117 117),(R (R (R Z4998 u53 53) u78 78) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1975 u118 118),Z5665,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2961 121),Z6857,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,(R Z4420 u127 127),Z514,Z514⟩,⟨Z1282,(R (R (R Z5288 u22 22) u53 53) u117 117),Z1282,Z1282⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5812 u53 53) u117 117),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3351,Z7080,Z3351,Z3351⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4747 u53 53) u78 78) u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1566,(R (R Z5408 u53 53) u117 117),Z1566,Z1566⟩,⟨Z2402,Z6200,Z2402,Z2402⟩,⟨Z3547,(R (R Z7297 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3833,(R (R Z7596 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R u84 Z901 84),(R (R Z4927 u22 22) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5568 u53 53) u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u56 Z2671 56),Z6656,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4219 u22 22),Z7836,(R u71 Z363 71)⟩,⟨Z1129,(R Z5022 u78 78),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z5701 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z545 u67 67),Z4473,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1358,(R Z5326 u127 127),Z1358,Z1358⟩,⟨Z2244,(R (R Z5864 u53 53) u117 117),Z2244,Z2244⟩,⟨Z3388,(R (R Z7131 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z4794,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1603 u127 127),Z5435,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2428,Z6292,Z2428,Z2428⟩,⟨Z3596,(R (R Z7356 u28 28) u92 92),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R Z7419 u108 108),(R u1 Z16 1)⟩,⟨Z775,Z4830,Z775,Z775⟩,⟨(R Z1658 u92 92),Z5476,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2482,Z6400,Z2482,Z2482⟩⟩,⟨⟨Z247,Z3886,(R Z7684 u108 108),Z247⟩,⟨(R Z969 u67 67),(R Z4958 u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1857,(R Z5606 u38 38),Z1857,Z1857⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6762,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4311 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R Z5206 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R (R (R Z5748 u38 38) u53 53) u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4608 u53 53) u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5353,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2267,Z6032,Z2267,Z2267⟩,⟨Z3447,(R (R Z7192 u28 28) u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7477,(R u1 Z37 1)⟩,⟨(R Z806 u78 78),(R (R (R Z4855 u38 38) u53 53) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1714,Z5513,Z1714,Z1714⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6476,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4055 u22 22) u78 78),(R (R Z7740 u28 28) u92 92),(R u7 Z312 7)⟩,⟨Z1023,(R (R Z4980 u38 38) u78 78),Z1023,Z1023⟩,⟨Z1951,(R (R Z5643 u53 53) u117 117),Z1951,Z1951⟩,⟨(R u57 Z2940 57),Z6833,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z476,(R Z4380 u38 38),Z476,Z476⟩,⟨(R u57 Z1244 57),(R (R Z5260 u22 22) u38 38),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),(R (R Z5779 u53 53) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R (R Z7058 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z641,(R (R Z4716 u53 53) u117 117),Z641,Z641⟩,⟨(R Z1547 u78 78),(R (R Z5378 u53 53) u117 117),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2342,Z6120,Z2342,Z2342⟩,⟨Z3500,(R (R Z7255 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R (R Z7568 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R u65 Z851 65),(R (R Z4879 u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1754 114),Z5542,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R Z2634 u35 35),(R (R (R Z6556 u28 28) u92 92) u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4105 u53 53) u78 78) u117 117),(R (R Z7768 u28 28) u92 92),(R u7 Z335 7)⟩,⟨Z1107,(R (R Z5005 u38 38) u78 78),Z1107,Z1107⟩,⟨(R u7 Z1986 7),Z5672,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6873,Z3018,Z3018⟩⟩,⟨⟨Z519,Z4439,Z519,Z519⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5306 u22 22) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5819 u53 53) u117 117),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3357,(R (R Z7097 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4772 u22 22),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1578,Z5418,Z1578,Z1578⟩,⟨Z2407,Z6224,Z2407,Z2407⟩,⟨Z3564,(R (R Z7310 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3854,(R Z7619 u108 108),(R u84 Z181 84)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z4938 u78 78),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1829,(R (R Z5582 u53 53) u117 117),Z1829,Z1829⟩,⟨(R u114 Z2694 114),(R Z6676 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4239 u22 22) u53 53) u117 117),Z7848,(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5032 u53 53) u78 78) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z5709 u38 38),Z2030,Z2030⟩,⟨Z3071,(R Z6928 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z550,(R (R Z4500 u53 53) u117 117),Z550,Z550⟩,⟨(R Z1365 u28 28),Z5330,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2248,Z5956,Z2248,Z2248⟩,⟨Z3415,(R (R Z7136 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),Z4799,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,Z5441,Z1614,Z1614⟩,⟨Z2440,Z6308,Z2440,Z2440⟩,⟨Z3611,(R (R Z7361 u28 28) u92 92),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z7438,(R u65 Z21 65)⟩,⟨Z780,(R Z4837 u127 127),Z780,Z780⟩,⟨(R u1 Z1677 1),Z5486,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2490,Z6416,Z2490,Z2490⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3983 u22 22),(R (R Z7696 u28 28) u92 92),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1002 84),(R (R Z4965 u78 78) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R (R Z5613 u53 53) u117 117),Z1871,Z1871⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6775 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z447,(R Z4328 u38 38),Z447,Z447⟩,⟨(R u56 Z1202 56),(R Z5227 u22 22),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2086 57),Z5754,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3230,(R Z7005 u108 108),Z3230,Z3230⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z4635 u53 53) u117 117),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1490,(R (R Z5359 u53 53) u117 117),Z1490,Z1490⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3456,(R Z7211 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R (R Z7491 u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z811,Z4860,Z811,Z811⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z5520 u127 127),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨(R u121 Z2548 121),Z6492,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4063 u78 78),(R (R Z7754 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R Z1049 u53 53),(R Z4984 u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1959,(R Z5652 u127 127),Z1959,Z1959⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6842 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z486,(R (R Z4405 u53 53) u117 117),Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5269 u22 22),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R Z5788 u127 127),Z2151,Z2151⟩,⟨Z3323,Z7066,Z3323,Z3323⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4734 u22 22) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1557,Z5390,Z1557,Z1557⟩,⟨Z2347,Z6168,Z2347,Z2347⟩,⟨Z3517,Z7263,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R Z7584 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4885 u53 53) u117 117),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u114 Z1758 114),Z5549,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u99 Z2649 99),Z6572,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4119 u78 78) u127 127),(R Z7783 u108 108),(R u7 Z339 7)⟩,⟨Z1114,(R (R (R Z5011 u38 38) u78 78) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5679 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R (R Z6891 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z529,Z4444,Z529,Z529⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨(R Z2213 u35 35),(R Z5831 u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3375,Z7112,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R Z4782 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,Z5422,Z1582,Z1582⟩,⟨Z2415,Z6244,Z2415,Z2415⟩,⟨Z3572,(R Z7328 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3861,(R Z7629 u108 108),(R u84 Z186 84)⟩,⟨(R u114 Z910 114),(R Z4942 u78 78),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1833,Z5588,Z1833,Z1833⟩,⟨(R u84 Z2701 84),(R Z6700 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z386,Z4256,Z386,Z386⟩,⟨(R u7 Z1146 7),(R (R (R Z5038 u53 53) u78 78) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2049 56),(R Z5715 u38 38),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6940,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z557,(R (R (R Z4539 u38 38) u53 53) u117 117),Z557,Z557⟩,⟨Z1386,(R (R Z5336 u53 53) u117 117),Z1386,Z1386⟩,⟨Z2252,Z5976,Z2252,Z2252⟩,⟨Z3424,(R Z7159 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),(R Z4812 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5450 u53 53) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z6332,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3616,Z7367,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7394 u108 108),(R u1 Z5 1)⟩,⟨Z768,Z4817,Z768,Z768⟩,⟨Z1646,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1646,Z1646⟩,⟨Z2461,Z6356,Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R (R Z7650 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),(R Z4950 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1843 u35 35),Z5596,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u84 Z2712 84),(R (R Z6738 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z415 65),Z4276,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5052 u53 53) u78 78) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R Z5730 u38 38),Z2067,Z2067⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R Z6972 u28 28) u92 92),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R Z571 u28 28),Z4564,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1392 u92 92),Z5342,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2257,Z5996,Z2257,Z2257⟩,⟨Z3434,(R Z7169 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R (R Z7451 u28 28) u92 92),(R u65 Z30 65)⟩,⟨Z791,(R (R Z4845 u53 53) u117 117),Z791,Z791⟩,⟨(R u65 Z1695 65),(R Z5502 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u108 108),Z6440,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z296,Z4012,Z7720,Z296⟩,⟨(R u84 Z1012 84),(R Z4971 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1897 u53 53),Z5625,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2885 56),Z6805,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z458,(R (R Z4355 u53 53) u117 117),Z458,Z458⟩,⟨(R u84 Z1219 84),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2102 57),Z5763,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7027 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4659 u53 53) u117 117),Z609,Z609⟩,⟨Z1498,(R (R (R Z5369 u38 38) u53 53) u117 117),Z1498,Z1498⟩,⟨(R Z2321 u61 61),Z6068,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3472,Z7236,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7533,(R u65 Z62 65)⟩,⟨(R u1 Z825 1),(R Z4867 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,(R Z5531 u127 127),Z1743,Z1743⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R Z6520 u108 108),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4076 u78 78),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),(R (R Z4991 u38 38) u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1971 u118 118),(R Z5661 u38 38),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2958 121),Z6850,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4416,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5283 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5800,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3337,Z7076,Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4741 u78 78),Z657,Z657⟩,⟨Z1563,(R (R Z5399 u53 53) u117 117),Z1563,Z1563⟩,⟨(R u126 Z2388 126),Z6188,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3525,(R Z7283 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z3823,(R (R (R Z7593 u28 28) u92 92) u108 108),Z159⟩,⟨Z895,(R (R Z4899 u53 53) u117 117),Z895,Z895⟩,⟨(R u99 Z1805 99),(R (R Z5562 u53 53) u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2659 99),Z6596,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4199 u22 22),(R Z7792 u108 108),(R u7 Z344 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5017 u53 53) u78 78) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),Z5691,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z6911,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z541 u67 67),(R Z4467 u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5320,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u99 Z2235 99),(R (R Z5848 u53 53) u117 117),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3384,Z7126,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4790,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,(R Z5430 u127 127),Z1600,Z1600⟩,⟨Z2425,Z6272,Z2425,Z2425⟩,⟨Z3591,Z7347,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R (R Z7413 u28 28) u92 92),(R u1 Z10 1)⟩,⟨Z772,(R Z4825 u127 127),Z772,Z772⟩,⟨(R Z1655 u92 92),(R (R Z5469 u53 53) u117 117),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6380,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R Z7678 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),(R Z4954 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 Z1850 99),(R Z5601 u38 38),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2833 56),Z6753,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4299 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5198 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R (R Z5737 u38 38) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6988 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z577,(R Z4588 u127 127),Z577,Z577⟩,⟨Z1464,(R (R Z5348 u53 53) u117 117),Z1464,Z1464⟩,⟨Z2261,Z6020,Z2261,Z2261⟩,⟨Z3443,(R Z7184 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3715,Z7474,(R (R u65 Z34 65) u67 67)⟩,⟨Z803,(R Z4851 u38 38),Z803,Z803⟩,⟨(R u65 Z1703 65),Z5509,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R (R Z6456 u28 28) u92 92),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4036 u53 53) u117 117),(R (R Z7735 u28 28) u92 92),(R u7 Z303 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4977 u78 78),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1920 u117 117),Z5633,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R Z6819 u28 28) u92 92),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z462,(R Z4368 u127 127),Z462,Z462⟩,⟨Z1235,(R (R (R Z5254 u22 22) u53 53) u117 117),Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R (R Z5770 u53 53) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7038,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z621,(R (R Z4695 u53 53) u117 117),Z621,Z621⟩,⟨(R u126 Z1539 126),Z5374,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2334,Z6100,Z2334,Z2334⟩,⟨Z3491,(R (R Z7251 u28 28) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R Z7553 u108 108),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),(R Z4875 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1750 114),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R Z6536 u28 28) u92 92),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4092 u78 78),(R (R (R Z7764 u28 28) u92 92) u108 108),(R u71 Z332 71)⟩,⟨Z1103,(R Z5000 u78 78),Z1103,Z1103⟩,⟨(R Z1976 u118 118),(R (R Z5668 u53 53) u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2962 121),Z6862,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,Z4421,Z515,Z515⟩,⟨Z1288,(R Z5290 u22 22),Z1288,Z1288⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R (R Z5813 u53 53) u117 117) u127 127),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3352,(R (R Z7085 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4749 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1568,(R (R Z5413 u53 53) u117 117),Z1568,Z1568⟩,⟨Z2403,Z6212,Z2403,Z2403⟩,⟨Z3548,Z7298,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3835,Z7599,(R Z165 u20 20)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z4929 u22 22) u78 78),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5570,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u56 Z2672 56),(R Z6660 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4224 u22 22),(R Z7838 u108 108),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5025 u53 53) u78 78) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5703 u53 53) u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3058 121),(R (R Z6922 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,Z4485,Z546,Z546⟩,⟨Z1361,Z5327,Z1361,Z1361⟩,⟨Z2245,(R (R (R Z5865 u53 53) u117 117) u127 127),Z2245,Z2245⟩,⟨Z3390,(R (R Z7132 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4795 u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1604 u127 127),Z5436,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2432,Z6296,Z2432,Z2432⟩,⟨Z3608,(R (R Z7357 u28 28) u92 92),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R (R Z7424 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z777,Z4833,Z777,Z777⟩,⟨Z1659,(R (R Z5477 u53 53) u117 117),Z1659,Z1659⟩,⟨Z2484,Z6404,Z2484,Z2484⟩⟩,⟨⟨(R Z268 u22 22),(R Z3898 u78 78),(R (R Z7691 u28 28) u92 92),(R Z268 u22 22)⟩,⟨(R u84 Z997 84),(R Z4959 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1860,Z5608,Z1860,Z1860⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6769 u28 28) u92 92),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4312 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,(R Z5214 u22 22),Z1177,Z1177⟩,⟨(R Z2081 u120 120),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3209 126),(R (R Z6999 u28 28) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4619 u127 127),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5355,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2268,Z6036,Z2268,Z2268⟩,⟨Z3451,Z7196,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,Z7478,(R u1 Z38 1)⟩,⟨(R Z807 u78 78),(R Z4857 u38 38),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1734 u38 38),Z5516,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6480 u108 108),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4056 u22 22) u78 78),(R (R Z7742 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R Z1044 u22 22),(R Z4981 u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1952,(R Z5646 u127 127),Z1952,Z1952⟩,⟨(R u57 Z2941 57),(R Z6835 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z480,Z4391,Z480,Z480⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),(R Z5782 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z7059,Z3320,Z3320⟩⟩,⟨⟨Z644,(R (R (R Z4719 u53 53) u117 117) u127 127),Z644,Z644⟩,⟨Z1553,Z5380,Z1553,Z1553⟩,⟨Z2344,Z6124,Z2344,Z2344⟩,⟨Z3501,Z7259,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,Z7572,(R u65 Z70 65)⟩,⟨(R u65 Z853 65),Z4881,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u114 Z1755 114),Z5543,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u99 Z2642 99),(R (R Z6560 u28 28) u92 92),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4107 u53 53) u78 78) u117 117),Z7770,(R u7 Z336 7)⟩,⟨Z1108,(R (R Z5007 u38 38) u78 78),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z5673,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z6874 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z522,Z4440,Z522,Z522⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5308 u22 22) u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2189,Z5821,Z2189,Z2189⟩,⟨Z3359,Z7101,Z3359,Z3359⟩⟩,⟨⟨Z705,(R Z4774 u22 22),Z705,Z705⟩,⟨Z1579,Z5419,Z1579,Z1579⟩,⟨Z2409,Z6232,Z2409,Z2409⟩,⟨Z3566,Z7314,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z182,Z3858,Z7620,Z182⟩,⟨Z907,(R Z4939 u78 78),Z907,Z907⟩,⟨Z1830,(R (R (R Z5583 u53 53) u117 117) u127 127),Z1830,Z1830⟩,⟨(R u114 Z2695 114),Z6680,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7849 u108 108),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5034 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2036 56),(R Z5710 u38 38),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6930,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4512 u127 127),Z551,Z551⟩,⟨Z1367,Z5332,Z1367,Z1367⟩,⟨Z2249,Z5964,Z2249,Z2249⟩,⟨Z3417,Z7139,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),Z4800,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5442 u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2448 u127 127),(R (R Z6312 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3613,Z7362,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R (R Z7444 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z782,(R Z4838 u38 38),Z782,Z782⟩,⟨(R u1 Z1678 1),(R Z5487 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2495,Z6420,Z2495,Z2495⟩⟩,⟨⟨Z289,Z3992,Z7699,Z289⟩,⟨(R u84 Z1003 84),(R Z4966 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1882,Z5615,Z1882,Z1882⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6777,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨Z450,Z4332,Z450,Z450⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5231 u22 22) u53 53) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u57 Z2089 57),(R (R Z5757 u53 53) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z7010,Z3231,Z3231⟩⟩,⟨⟨Z599,(R (R Z4636 u53 53) u117 117),Z599,Z599⟩,⟨Z1494,Z5361,Z1494,Z1494⟩,⟨(R (R Z2316 u46 46) u61 61),Z6052,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,(R (R Z7217 u28 28) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,Z7500,(R u1 Z42 1)⟩,⟨(R u1 Z814 1),Z4861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1738 u38 38) u50 50),Z5522,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u114 Z2589 114),(R (R Z6496 u28 28) u92 92),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4064 u78 78),(R (R (R Z7755 u28 28) u92 92) u108 108),(R u71 Z320 71)⟩,⟨Z1051,(R Z4986 u78 78),Z1051,Z1051⟩,⟨Z1961,(R Z5653 u38 38),Z1961,Z1961⟩,⟨(R u121 Z2954 121),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4407 u53 53) u117 117),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5792 u53 53) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3325,Z7068,Z3325,Z3325⟩⟩,⟨⟨(R Z650 u78 78),(R Z4735 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1558,Z5392,Z1558,Z1558⟩,⟨(R u126 Z2377 126),Z6172,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,Z7278,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R (R Z7588 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z4887,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1760,(R Z5550 u127 127),Z1760,Z1760⟩,⟨(R u99 Z2651 99),Z6580,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4120 u78 78) u127 127),Z7784,(R u7 Z340 7)⟩,⟨Z1116,(R Z5012 u78 78),Z1116,Z1116⟩,⟨(R Z1998 u35 35),Z5680,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u57 Z3029 57),Z6892,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z532,(R (R Z4455 u53 53) u117 117),Z532,Z532⟩,⟨(R (R Z1336 u92 92) u122 122),Z5315,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u99 Z2226 99),(R (R Z5833 u53 53) u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3376,(R Z7114 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),Z4785,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1584,Z5423,Z1584,Z1584⟩,⟨Z2417,Z6248,Z2417,Z2417⟩,⟨Z3574,(R (R Z7333 u28 28) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3862,Z7637,(R u84 Z187 84)⟩,⟨Z917,(R Z4944 u78 78),Z917,Z917⟩,⟨Z1835,Z5589,Z1835,Z1835⟩,⟨(R u84 Z2702 84),Z6708,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z387,Z4260,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5040 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u38 38),(R (R Z5716 u38 38) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6942 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z559,(R (R (R Z4540 u38 38) u53 53) u117 117),Z559,Z559⟩,⟨(R Z1388 u92 92),Z5338,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2253,Z5980,Z2253,Z2253⟩,⟨Z3425,(R Z7163 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z4813,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u127 127),(R Z6336 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3617,(R Z7384 u108 108),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R (R Z7401 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z769,Z4818,Z769,Z769⟩,⟨Z1652,(R (R Z5463 u38 38) u127 127),Z1652,Z1652⟩,⟨Z2463,Z6360,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,Z7654,(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R (R Z4951 u78 78) u127 127),Z943,Z943⟩,⟨(R u99 Z1845 99),(R Z5597 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2825,Z6742,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4284,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5053 u53 53) u78 78) u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R (R Z5731 u38 38) u127 127),Z2069,Z2069⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6976,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4573 u53 53) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1393,Z5344,Z1393,Z1393⟩,⟨Z2258,Z6008,Z2258,Z2258⟩,⟨Z3437,(R (R Z7178 u28 28) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7455,(R u65 Z31 65)⟩,⟨Z794,Z4847,Z794,Z794⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5504 u53 53) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2504,Z6444,Z2504,Z2504⟩⟩,⟨⟨(R Z297 u78 78),Z4020,(R Z7723 u108 108),(R Z297 u78 78)⟩,⟨(R u84 Z1015 84),(R Z4972 u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1899,(R (R Z5628 u53 53) u117 117),Z1899,Z1899⟩,⟨(R u56 Z2888 56),(R (R Z6808 u28 28) u92 92),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z459,(R (R Z4356 u53 53) u117 117),Z459,Z459⟩,⟨(R u84 Z1220 84),(R Z5245 u22 22),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2112 121),(R (R Z5764 u53 53) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3302 126),(R Z7032 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,(R (R Z4660 u53 53) u117 117),Z615,Z615⟩,⟨(R u126 Z1530 126),(R Z5371 u38 38),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2325,Z6080,Z2325,Z2325⟩,⟨Z3475,Z7242,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R Z7535 u108 108),(R u65 Z63 65)⟩,⟨(R u1 Z830 1),Z4869,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u114 Z1744 114),(R Z5532 u38 38),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6524,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4084 u78 78),(R (R Z7760 u28 28) u92 92),(R u71 Z326 71)⟩,⟨(R Z1073 u117 117),(R Z4992 u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1973 u118 118),Z5663,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2959 121),(R Z6852 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,(R Z4417 u127 127),Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5285 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R (R Z5807 u53 53) u117 117),Z2171,Z2171⟩,⟨Z3339,Z7077,Z3339,Z3339⟩⟩,⟨⟨Z663,(R Z4744 u78 78),Z663,Z663⟩,⟨Z1564,Z5401,Z1564,Z1564⟩,⟨(R u126 Z2391 126),Z6192,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,(R Z7288 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3829,(R (R Z7594 u28 28) u92 92),(R Z162 u20 20)⟩,⟨(R u114 Z897 114),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5564,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2661,Z6600,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z361 71),(R Z4203 u22 22),(R Z7833 u108 108),(R u71 Z361 71)⟩,⟨(R Z1127 u118 118),(R Z5019 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5692 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3046 121),(R Z6913 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4468 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1341,(R (R Z5323 u53 53) u117 117),Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R (R (R Z5849 u53 53) u117 117) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3385,(R (R Z7128 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4791,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1601 u127 127),(R Z5432 u38 38),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2426,Z6276,Z2426,Z2426⟩,⟨Z3593,(R Z7349 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,Z7417,(R u1 Z12 1)⟩,⟨Z773,(R Z4827 u38 38),Z773,Z773⟩,⟨Z1656,Z5471,Z1656,Z1656⟩,⟨(R (R Z2478 u46 46) u64 64),Z6384,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R Z7682 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R (R Z4955 u38 38) u78 78),Z958,Z958⟩,⟨(R u99 Z1851 99),(R Z5603 u38 38),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u56 Z2834 56),(R (R Z6754 u28 28) u92 92),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4300 u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z5200 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,(R (R (R Z5743 u38 38) u53 53) u117 117),Z2078,Z2078⟩,⟨(R u126 Z3199 126),(R (R Z6992 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z583,Z4595,Z583,Z583⟩,⟨(R (R Z1469 u30 30) u61 61),Z5350,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2262,Z6024,Z2262,Z2262⟩,⟨Z3445,Z7185,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7475 u108 108),Z35⟩,⟨Z804,(R Z4852 u38 38),Z804,Z804⟩,⟨(R u65 Z1704 65),(R Z5510 u38 38),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z6460,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4047 u127 127),(R (R Z7736 u28 28) u92 92),(R u7 Z304 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z4978 u78 78) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1921 u117 117),(R (R Z5634 u53 53) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 Z2897 56),Z6823,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z469,Z4372,Z469,Z469⟩,⟨(R u57 Z1239 57),(R Z5256 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z5772,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,(R (R Z7043 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z623,(R (R Z4696 u53 53) u117 117),Z623,Z623⟩,⟨(R u126 Z1541 126),Z5375,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6108,Z2336,Z2336⟩,⟨Z3495,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R Z7557 u108 108),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),Z4876,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 Z1752 114),(R Z5540 u38 38),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2613,(R (R Z6548 u28 28) u92 92),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4093 u78 78),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1104,(R (R Z5001 u78 78) u127 127),Z1104,Z1104⟩,⟨Z1977,Z5670,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6869,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z517,(R Z4428 u38 38),Z517,Z517⟩,⟨Z1296,(R (R (R Z5294 u22 22) u53 53) u117 117),Z1296,Z1296⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5816 u127 127),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3353,(R Z7091 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4750 u78 78) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1571,(R (R (R Z5414 u53 53) u117 117) u127 127),Z1571,Z1571⟩,⟨Z2404,Z6216,Z2404,Z2404⟩,⟨Z3550,Z7301,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3837,Z7611,(R Z166 u20 20)⟩,⟨(R u84 Z904 84),(R (R (R (R Z4933 u22 22) u53 53) u78 78) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5571 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2674,Z6664,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z365 71),(R Z4227 u22 22),(R Z7839 u108 108),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5027 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5704 u53 53) u117 117) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3059 121),Z6923,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,Z4488,Z547,Z547⟩,⟨(R Z1363 u28 28),Z5328,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2246,(R Z5868 u127 127),Z2246,Z2246⟩,⟨Z3412,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),Z4797,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1605 u127 127),Z5438,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2434,Z6300,Z2434,Z2434⟩,⟨Z3609,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7428,(R u1 Z18 1)⟩,⟨Z778,(R (R Z4834 u53 53) u117 117),Z778,Z778⟩,⟨(R u1 Z1666 1),Z5481,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,Z6408,Z2488,Z2488⟩⟩,⟨⟨(R Z269 u38 38),Z3922,(R (R (R Z7693 u28 28) u92 92) u108 108),(R Z269 u38 38)⟩,⟨(R u84 Z999 84),(R (R (R Z4962 u53 53) u78 78) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1863,Z5609,Z1863,Z1863⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6770,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z436,Z4320,Z436,Z436⟩,⟨Z1182,(R (R (R Z5218 u22 22) u53 53) u117 117),Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R (R Z5752 u38 38) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u122 122) 126),(R (R Z7000 u28 28) u92 92),(R u126 (R (R Z3210 u118 118) u122 122) 126),(R u126 (R (R Z3210 u118 118) u122 122) 126)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4623,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1485,Z5356,Z1485,Z1485⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3452,(R Z7198 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,Z7482,(R u1 Z39 1)⟩,⟨(R Z808 u78 78),(R (R Z4858 u38 38) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5517 u53 53) u117 117),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6484,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4060 u78 78),(R (R Z7746 u28 28) u92 92),(R u7 Z316 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4982 u78 78),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1954,(R (R Z5648 u53 53) u117 117),Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z6838,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z481,Z4392,Z481,Z481⟩,⟨(R u57 Z1248 57),(R (R Z5266 u22 22) u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R (R Z5784 u53 53) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z7062,Z3321,Z3321⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4720 u53 53) u117 117) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1554,(R Z5381 u127 127),Z1554,Z1554⟩,⟨Z2345,Z6136,Z2345,Z2345⟩,⟨Z3503,(R Z7261 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R (R Z7578 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z859,(R Z4882 u127 127),Z859,Z859⟩,⟨Z1756,Z5544,Z1756,Z1756⟩,⟨(R u99 Z2645 99),(R (R Z6564 u28 28) u92 92),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4108 u53 53) u78 78) u117 117),(R Z7772 u108 108),(R u7 Z337 7)⟩,⟨Z1110,(R (R (R (R Z5008 u38 38) u53 53) u78 78) u117 117),Z1110,Z1110⟩,⟨(R u7 Z1992 7),(R (R Z5676 u53 53) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6879 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z523,Z4441,Z523,Z523⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2196,(R Z5822 u127 127),Z2196,Z2196⟩,⟨Z3372,(R Z7103 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R Z4776 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,(R Z5420 u38 38),Z1580,Z1580⟩,⟨Z2412,Z6236,Z2412,Z2412⟩,⟨Z3569,(R (R Z7322 u28 28) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3859,Z7622,(R u84 Z183 84)⟩,⟨(R u114 Z908 114),(R Z4940 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1831,(R Z5586 u127 127),Z1831,Z1831⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6688,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4248 u22 22),(R Z7850 u108 108),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R (R Z5035 u78 78) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2038 56),(R Z5712 u38 38),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6936 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z553,(R Z4524 u38 38),Z553,Z553⟩,⟨Z1379,Z5333,Z1379,Z1379⟩,⟨Z2250,Z5968,Z2250,Z2250⟩,⟨Z3420,(R Z7141 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z746 71),Z4801,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5444,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2449,Z6316,Z2449,Z2449⟩,⟨Z3614,Z7364,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R (R Z7447 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z783,Z4839,Z783,Z783⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5490 u53 53) u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2500,Z6428,Z2500,Z2500⟩⟩,⟨⟨Z292,Z3996,(R Z7701 u108 108),Z292⟩,⟨(R u84 Z1006 84),(R Z4967 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1893 u38 38),(R Z5616 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R Z6783 u28 28) u92 92),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z452,Z4340,Z452,Z452⟩,⟨(R u84 Z1209 84),(R Z5233 u22 22),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2091 57),Z5759,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7022,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z602,Z4644,Z602,Z602⟩,⟨Z1495,(R Z5362 u127 127),Z1495,Z1495⟩,⟨(R (R Z2318 u46 46) u61 61),Z6056,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3469,Z7221,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R Z7518 u108 108),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),Z4863,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1739,Z5525,Z1739,Z1739⟩,⟨(R u114 Z2590 114),Z6500,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4065 u78 78),(R (R Z7756 u28 28) u92 92),(R u71 Z321 71)⟩,⟨Z1054,(R (R (R Z4987 u53 53) u78 78) u117 117),Z1054,Z1054⟩,⟨Z1963,(R Z5656 u38 38),Z1963,Z1963⟩,⟨(R u121 Z2955 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4408 u53 53) u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5275 u22 22),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5794,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨Z651,(R Z4737 u78 78),Z651,Z651⟩,⟨Z1559,(R (R Z5393 u53 53) u117 117),Z1559,Z1559⟩,⟨(R u126 Z2380 126),Z6176,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R Z7279 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R (R Z7589 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R Z4888 u127 127),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨(R u99 Z1793 99),Z5551,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2655 99),Z6584,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4191 u22 22),Z7786,(R u7 Z341 7)⟩,⟨Z1119,(R Z5013 u78 78),Z1119,Z1119⟩,⟨(R u71 Z2007 71),(R Z5686 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z6895,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z535,(R (R Z4456 u53 53) u117 117),Z535,Z535⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5316 u38 38),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u99 Z2230 99),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3378,Z7116,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),Z4786,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,Z5426,Z1585,Z1585⟩,⟨Z2418,Z6252,Z2418,Z2418⟩,⟨Z3575,Z7334,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3863,(R Z7639 u108 108),(R Z189 u67 67)⟩,⟨(R Z938 u20 20),(R Z4945 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1836,Z5590,Z1836,Z1836⟩,⟨(R u114 Z2706 114),Z6725,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u1 Z389 1),Z4263,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R (R Z5041 u78 78) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R (R (R Z5721 u38 38) u53 53) u117 117),Z2057,Z2057⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z6955 u108 108),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨Z561,(R Z4548 u38 38),Z561,Z561⟩,⟨(R Z1389 u92 92),(R Z5339 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨Z3427,Z7165,Z3427,Z3427⟩⟩,⟨⟨Z754,Z4814,Z754,Z754⟩,⟨Z1634,(R Z5454 u38 38),Z1634,Z1634⟩,⟨(R Z2453 u127 127),Z6340,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3618,(R Z7388 u108 108),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z7405,(R u1 Z7 1)⟩,⟨Z770,(R (R Z4822 u53 53) u117 117),Z770,Z770⟩,⟨(R Z1653 u92 92),Z5465,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2472,(R (R Z6364 u28 28) u92 92),Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R Z7656 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),(R Z4952 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 Z1847 99),(R Z5598 u38 38),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 Z2830 56),(R Z6744 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4288,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R Z5056 u78 78) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R (R (R Z5734 u38 38) u53 53) u117 117),Z2071,Z2071⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6978 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z573,(R (R Z4575 u53 53) u117 117),Z573,Z573⟩,⟨Z1447,Z5345,Z1447,Z1447⟩,⟨Z2259,Z6012,Z2259,Z2259⟩,⟨Z3439,Z7179,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R Z7457 u108 108),(R u65 Z32 65)⟩,⟨Z801,(R Z4848 u127 127),Z801,Z801⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2505 u108 108),Z6448,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R Z298 u78 78),Z4024,(R Z7727 u108 108),(R Z298 u78 78)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4974 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1902,Z5630,Z1902,Z1902⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6812,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z460,Z4364,Z460,Z460⟩,⟨(R u84 Z1225 84),(R (R Z5246 u22 22) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2115 121),Z5766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),(R Z7033 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨(R u126 Z1533 126),(R (R Z5372 u38 38) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2330,Z6084,Z2330,Z2330⟩,⟨Z3488,(R Z7244 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,Z7540,(R u65 Z64 65)⟩,⟨(R u65 Z840 65),(R (R Z4872 u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1746 114),(R Z5534 u38 38),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6528,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4089 u78 78),(R (R Z7762 u28 28) u92 92),(R u71 Z330 71)⟩,⟨(R Z1074 u117 117),(R Z4995 u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1974 u118 118),Z5664,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2960 121),Z6855,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z503,(R Z4419 u127 127),Z503,Z503⟩,⟨(R u121 Z1280 121),(R Z5287 u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z5810 u127 127),Z2180,Z2180⟩,⟨Z3341,(R Z7078 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R Z673 u30 30),(R Z4746 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1565,(R Z5402 u127 127),Z1565,Z1565⟩,⟨Z2401,(R (R Z6196 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3546,(R Z7289 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z163,Z3830,(R (R Z7595 u28 28) u92 92),Z163⟩,⟨(R u114 Z899 114),(R (R Z4921 u22 22) u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5565 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2666,Z6628,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z362 71),(R Z4207 u22 22),Z7835,(R u71 Z362 71)⟩,⟨(R Z1128 u118 118),(R (R Z5020 u78 78) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2018 71),(R (R Z5698 u53 53) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),Z6919,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z544 u67 67),(R Z4472 u38 38),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1355,Z5325,Z1355,Z1355⟩,⟨Z2243,(R Z5852 u127 127),Z2243,Z2243⟩,⟨Z3386,(R (R Z7129 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4792,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1602 u127 127),Z5433,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2427,Z6284,Z2427,Z2427⟩,⟨Z3595,(R (R Z7353 u28 28) u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,Z7418,(R u1 Z15 1)⟩,⟨Z774,Z4828,Z774,Z774⟩,⟨(R Z1657 u92 92),(R Z5472 u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6392,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3885,(R Z7683 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,(R Z4956 u78 78),Z961,Z961⟩,⟨(R u99 Z1854 99),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2843,Z6758,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z428 65),Z4305,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),(R (R Z5746 u38 38) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3202 126),(R (R Z6995 u28 28) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4607 u53 53) u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5351 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2264,Z6028,Z2264,Z2264⟩,⟨Z3446,Z7186,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7476,(R u1 Z36 1)⟩,⟨(R Z805 u78 78),(R Z4854 u38 38),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z6472,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4048 u127 127),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u7 Z305 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z4979 u78 78),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1923 u117 117),(R Z5637 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6830,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z470,Z4376,Z470,Z470⟩,⟨(R u57 Z1242 57),(R (R Z5257 u22 22) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R Z5773 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,(R Z7049 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z625,(R (R Z4715 u53 53) u117 117),Z625,Z625⟩,⟨(R u126 Z1544 126),Z5377,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2339,Z6112,Z2339,Z2339⟩,⟨Z3498,(R (R Z7254 u28 28) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7561 u108 108),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),Z4878,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,(R (R Z5541 u38 38) u127 127),Z1753,Z1753⟩,⟨Z2620,(R (R Z6552 u28 28) u92 92),Z2620,Z2620⟩⟩,⟨⟨Z334,(R Z4096 u78 78),(R (R Z7767 u28 28) u92 92),Z334⟩,⟨Z1105,(R (R Z5002 u38 38) u78 78),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5671 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6871,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z518,Z4432,Z518,Z518⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R (R Z5303 u22 22) u53 53) u117 117),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2187 u122 122),Z5818,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3355,Z7093,Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4768 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1574,(R Z5417 u127 127),Z1574,Z1574⟩,⟨Z2405,(R Z6220 u108 108),Z2405,Z2405⟩,⟨Z3563,(R Z7303 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3841,Z7618,(R u84 Z179 84)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4937 u78 78),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1818,(R (R Z5577 u53 53) u117 117),Z1818,Z1818⟩,⟨(R u56 Z2683 56),Z6672,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4228 u22 22),(R Z7845 u108 108),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z5029 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5707 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z6926,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,(R (R Z4499 u53 53) u117 117),Z548,Z548⟩,⟨(R Z1364 u28 28),(R Z5329 u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,(R (R (R Z5871 u53 53) u117 117) u127 127),Z2247,Z2247⟩,⟨Z3413,(R (R Z7135 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),(R Z4798 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,(R (R Z5439 u53 53) u117 117),Z1606,Z1606⟩,⟨Z2438,Z6304,Z2438,Z2438⟩,⟨Z3610,(R (R Z7360 u28 28) u92 92),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7430 u108 108),(R u65 Z20 65)⟩,⟨Z779,Z4836,Z779,Z779⟩,⟨(R u1 Z1669 1),(R (R Z5484 u53 53) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2489,(R (R Z6412 u28 28) u92 92),Z2489,Z2489⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3976 u78 78),(R (R Z7695 u28 28) u92 92),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1000 84),(R Z4964 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1870 u108 108),Z5610,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6773,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z440,Z4324,Z440,Z440⟩,⟨(R u56 Z1191 56),(R Z5222 u22 22),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2083,Z5753,Z2083,Z2083⟩,⟨Z3228,Z7003,Z3228,Z3228⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4624,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1487,Z5358,Z1487,Z1487⟩,⟨Z2308,Z6044,Z2308,Z2308⟩,⟨Z3454,Z7209,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3727,(R Z7485 u108 108),(R u1 Z40 1)⟩,⟨(R Z810 u78 78),Z4859,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1736 u50 50),Z5519,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u121 Z2547 121),Z6488,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4061 u78 78),(R (R Z7747 u28 28) u92 92),(R u7 Z317 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z4983 u78 78),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1957,(R (R (R Z5649 u53 53) u117 117) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R (R Z6839 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z482,Z4396,Z482,Z482⟩,⟨(R u121 Z1265 121),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,(R (R (R Z5785 u53 53) u117 117) u127 127),Z2136,Z2136⟩,⟨Z3322,(R Z7064 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z647 u78 78),(R Z4732 u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1556,(R (R Z5386 u53 53) u117 117),Z1556,Z1556⟩,⟨Z2346,Z6152,Z2346,Z2346⟩,⟨Z3505,Z7262,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3760,Z7582,Z87⟩,⟨Z864,Z4884,Z864,Z864⟩,⟨(R u114 Z1757 114),(R (R Z5547 u53 53) u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u99 Z2647 99),(R (R Z6568 u28 28) u92 92),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4116 u78 78),Z7782,(R u7 Z338 7)⟩,⟨Z1113,(R (R Z5010 u38 38) u78 78),Z1113,Z1113⟩,⟨(R u7 Z1993 7),Z5678,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6884,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z526,Z4443,Z526,Z526⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5313,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u35 35),(R (R Z5828 u53 53) u117 117),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3373,(R (R Z7108 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4780 u22 22) u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,Z5421,Z1581,Z1581⟩,⟨Z2413,Z6240,Z2413,Z2413⟩,⟨Z3570,Z7326,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z185,Z3860,(R Z7623 u108 108),Z185⟩,⟨(R u114 Z909 114),(R (R Z4941 u38 38) u78 78),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1832,(R Z5587 u38 38),Z1832,Z1832⟩,⟨Z2700,(R Z6692 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4251 u22 22) u127 127),(R Z7851 u108 108),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z5037 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6937,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z555,(R Z4527 u38 38),Z555,Z555⟩,⟨Z1384,Z5335,Z1384,Z1384⟩,⟨Z2251,Z5972,Z2251,Z2251⟩,⟨Z3422,Z7143,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4809 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5447,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u127 127),Z6328,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3615,(R Z7366 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3692,(R (R (R Z7449 u28 28) u92 92) u108 108),(R u65 Z28 65)⟩,⟨Z784,Z4840,Z784,Z784⟩,⟨(R u65 Z1692 65),Z5492,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u108 108),Z6432,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R Z294 u78 78),Z3997,(R Z7708 u108 108),(R Z294 u78 78)⟩,⟨(R u84 Z1008 84),(R (R Z4968 u38 38) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5621 u53 53) u117 117),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6787,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z453,Z4343,Z453,Z453⟩,⟨Z1210,(R (R Z5236 u22 22) u38 38),Z1210,Z1210⟩,⟨(R u57 Z2095 57),(R Z5760 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7024,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z603,(R Z4647 u127 127),Z603,Z603⟩,⟨Z1496,(R Z5365 u38 38),Z1496,Z1496⟩,⟨(R (R Z2319 u46 46) u61 61),Z6060,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3470,Z7232,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R (R Z7525 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u1 Z821 1),(R (R Z4864 u53 53) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1740,(R (R Z5528 u53 53) u117 117),Z1740,Z1740⟩,⟨(R u114 Z2596 114),Z6512,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4068 u78 78),(R (R Z7757 u28 28) u92 92),(R u71 Z322 71)⟩,⟨Z1060,(R Z4989 u78 78),Z1060,Z1060⟩,⟨Z1965,(R Z5658 u38 38),Z1965,Z1965⟩,⟨(R u121 Z2956 121),(R (R Z6846 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z489 u78 78),Z4413,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1274 121),(R (R Z5276 u22 22) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2160 u58 58),(R Z5795 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3333,(R (R Z7072 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z653,(R Z4738 u78 78),Z653,Z653⟩,⟨Z1560,Z5395,Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z6180,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,Z7280,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3787,(R (R Z7591 u28 28) u92 92),Z141⟩,⟨(R u84 Z891 84),(R (R Z4894 u53 53) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1794 99),(R Z5558 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2656 99),(R Z6588 u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4195 u22 22),(R Z7787 u108 108),(R u7 Z342 7)⟩,⟨(R Z1124 u118 118),(R Z5014 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5688,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3031 57),(R Z6897 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z538,Z4461,Z538,Z538⟩,⟨(R (R Z1338 u92 92) u122 122),Z5317,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u99 Z2232 99),(R Z5837 u127 127),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3380,(R (R Z7118 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z4787,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,(R (R Z5427 u53 53) u117 117),Z1590,Z1590⟩,⟨Z2423,(R (R Z6256 u28 28) u92 92),Z2423,Z2423⟩,⟨Z3579,Z7337,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3864,(R (R Z7646 u28 28) u92 92),Z194⟩,⟨(R Z940 u20 20),(R Z4947 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,Z5591,Z1837,Z1837⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6732,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u1 Z392 1),Z4264,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z5047 u53 53) u78 78) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z5727 u38 38),Z2058,Z2058⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z6961 u28 28) u92 92),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z564,(R (R Z4552 u38 38) u127 127),Z564,Z564⟩,⟨(R Z1390 u92 92),Z5340,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2255,Z5988,Z2255,Z2255⟩,⟨Z3428,(R Z7167 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z4815 u38 38),Z758,Z758⟩,⟨Z1640,(R Z5456 u38 38),Z1640,Z1640⟩,⟨Z2454,Z6348,Z2454,Z2454⟩,⟨Z3619,(R Z7392 u108 108),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38531 ok38531)
