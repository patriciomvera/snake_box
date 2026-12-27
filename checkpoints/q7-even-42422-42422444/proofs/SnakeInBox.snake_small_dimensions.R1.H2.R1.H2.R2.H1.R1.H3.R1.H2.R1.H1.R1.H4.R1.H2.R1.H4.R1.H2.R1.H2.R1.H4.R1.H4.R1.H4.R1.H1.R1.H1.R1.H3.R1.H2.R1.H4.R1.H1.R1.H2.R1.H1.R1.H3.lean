import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s26738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98965375451188) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 918833286741590068) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477220814650114056) (lf 909815094786473992) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16577650871) (lf 936849888703545382) (lf 16577650871) (lf 16577650871))) (node (node (lf 106507) (lf 7114375179) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 116556286296122) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 7305586270103599759372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3326235)) (node (node (lf 1812127763) (lf 7114358808) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 1008922871475208276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1835220) (lf 7010528441314304147476) (lf 1835220) (lf 1835220)) (lf 3277139)) (node (node (lf 15944730714125) (lf 85769021341724) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421857) (lf 134702523875376) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181492323) (lf 8191246163922941165590) (lf 7181492323) (lf 7181492323)) (lf 9060286488))) (node (node (node (lf 1204359) (lf 100064887128118) (lf 1204359) (lf 1204359)) (node (lf 12416508041) (lf 1008905279691817012) (lf 12416508041) (lf 12416508041)) (node (lf 981896882577490058) (lf 6494019600652427411464) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3162371) (lf 891813893100847152) (lf 3162371) (lf 3162371))) (node (node (lf 112710479126669) (lf 98959939239960) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 8043735284817523802176) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 7010528436916257636364) (lf 6107619411) (lf 6107619411)) (lf 3195179)) (node (node (lf 46731190542357) (lf 8043591149838238384156) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 119854821310554) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 7453367392674450538516) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440993)) (node (node (lf 103914386137229) (lf 94565114118188) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570617411) (lf 5460866824533992112136) (lf 5570617411) (lf 5570617411)) (node (lf 7181459499) (lf 936849887898239002) (lf 7181459499) (lf 7181459499)) (lf 9060679704))) (node (node (node (lf 4630618117) (lf 116557292929096) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 918834386253217846) (lf 58827831894059) (lf 58827831894059)) (node (lf 121509793800333) (lf 1071957875511640072) (lf 121509793800333) (lf 121509793800333)) (node (lf 3326217) (lf 936859785516154954) (lf 3326217) (lf 3326217))) (node (node (lf 1187979) (lf 123151745237016) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 105560230641728) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 7305586274501646270484) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3440955)) (node (node (lf 954862087519248516) (lf 85768752545820) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105565532897460) (lf 134702523547656) (lf 105565532897460) (lf 105565532897460)) (node (lf 52232909938767) (lf 101165808402454) (lf 52232909938767) (lf 52232909938767)) (lf 3506547)) (node (node (lf 123708011454621) (lf 94565114347564) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 6124985639985762959368) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958097) (lf 936845490254381104) (lf 1958097) (lf 1958097)) (lf 85771235967004))) (node (node (node (lf 188423) (lf 117656804704342) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 100063612059702) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 6124985642184786214924) (lf 7449862223) (lf 7449862223)) (lf 3277077)) (node (node (lf 5436219409) (lf 112156897542168) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8053882952) (lf 12282388643) (lf 12282388643)) (node (lf 14430134423) (lf 999887088139354132) (lf 14430134423) (lf 14430134423)) (lf 3260743)) (node (node (lf 153933305790472) (lf 8043735265026314502172) (lf 153933305790472) (lf 153933305790472)) (node (lf 35738356244511) (lf 134702523662358) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556818512) (lf 828759098526138390) (lf 193520556818512) (lf 193520556818512)) (lf 9060286475)) (node (node (lf 12013854883) (lf 98962757861428) (lf 12013854883) (lf 12013854883)) (node (lf 56630687883331) (lf 7305586267904576503816) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023603) (lf 936859783905542218) (lf 2023603) (lf 2023603)) (lf 94567060504620)))) (node (node (node (node (lf 155659) (lf 98965375500340) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 954862083894837300) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081278531) (lf 6272631650169745866760) (lf 50033081278531) (lf 50033081278531)) (node (lf 3080313) (lf 7305793449980110340134) (lf 3080313) (lf 3080313))) (node (node (lf 1155211) (lf 85765799510040) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 119854821228602) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 6272586616372495335436) (lf 123709085573325) (lf 123709085573325)) (lf 3490077)) (node (node (lf 10403094675) (lf 8053932056) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 116556286476372) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 7231916391796985692180) (lf 50033349713947) (lf 50033349713947)) (lf 3490133)) (node (node (lf 1279038238836817932) (lf 810742498040643628) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171361) (lf 134703329247300) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778806309) (lf 792721505682587674) (lf 6778806309) (lf 6778806309)) (lf 117656804573208))) (node (node (node (lf 1335435) (lf 116557561364538) (lf 1335435) (lf 1335435)) (node (lf 11879620745) (lf 98964100431924) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921869) (lf 7674611221371986198536) (lf 44535388921869) (lf 44535388921869)) (node (lf 3252619) (lf 7674737344151785357360) (lf 3252619) (lf 3252619))) (node (node (lf 112711552966797) (lf 981883680853491736) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 954868682172563520) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 7674638245168773726220) (lf 14430150867) (lf 14430150867)) (lf 3178801)) (node (node (lf 83417800140907063963435012) (lf 810733701947621404) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505322647) (lf 123153356243040) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 7674737328758622568468) (lf 14832853149) (lf 14832853149)) (lf 3424615)) (node (node (lf 8117414157133615939732) (lf 918828889097732140) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161584323) (lf 6051162634893771505672) (lf 14161584323) (lf 14161584323)) (node (lf 876621) (lf 882795697656070180) (lf 876621) (lf 876621)) (lf 774704907143184412))) (node (node (node (lf 9463472261) (lf 9060532296) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 963870382661222454) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990904631520952460) (lf 7453367386077380771848) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260685) (lf 7674737355146901635140) (lf 3260685) (lf 3260685))) (node (node (lf 1433739) (lf 8053538840) (lf 1433739) (lf 1433739)) (node (lf 1581233) (lf 112157300195400) (lf 1581233) (lf 1581233)) (node (lf 117112149942421) (lf 6493947549655459119124) (lf 117112149942421) (lf 117112149942421)) (lf 3350935)) (node (node (lf 47830836387863) (lf 8043645193033766928412) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414164371814563866) (lf 1103492968507588616) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913148743045081579550) (lf 999887088273571862) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3424633)) (node (node (lf 123158188531868) (lf 819754092120686644) (lf 123158188531868) (lf 123158188531868)) (node (lf 117111747289283) (lf 7305577260705321746440) (lf 117111747289283) (lf 117111747289283)) (node (lf 15973613744) (lf 111063023747146) (lf 15973613744) (lf 15973613744)) (lf 819749699509993516))) (node (node (node (lf 1237127) (lf 119856096428122) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 105560230330426) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 7010429357724455305228) (lf 16040730831) (lf 16040730831)) (lf 3277079)) (node (node (lf 14026940557) (lf 116554944118808) (lf 14026940557) (lf 14026940557)) (node (lf 169328347856932) (lf 954875278302806092) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577650887) (lf 7305649324896429572116) (lf 16577650887) (lf 16577650887)) (lf 3457353)) (node (node (lf 50029859676187) (lf 954848890963263516) (lf 50029859676187) (lf 50029859676187)) (node (lf 11732417495893667069982) (lf 134701986873392) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 23623114832) (lf 882806692101259286) (lf 23623114832) (lf 23623114832)) (lf 85770966892568)) (node (node (lf 1351717) (lf 7822284277342989189172) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 828747002958528520) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108019663920054450) (lf 936849888569327652) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94567328989228)))) (node (node (node (node (lf 548883) (lf 100064618414134) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 963869283015376948) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 8191093033839028895752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16376365244) (lf 8191246172719034187814) (lf 16376365244) (lf 16376365244))) (node (node (lf 1155085) (lf 85768618082328) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 7114358842) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 882793497290637324) (lf 123709085556881) (lf 123709085556881)) (lf 3227941)) (node (node (lf 12013723795) (lf 8043555121041219354652) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 117654858530902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 882806691967041556) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359067)) (node (node (lf 103914654638235) (lf 918828887084318764) (lf 103914654638235) (lf 103914654638235)) (node (lf 869299194305118368) (lf 1103490773108179006) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808136231) (lf 6272631660065350516762) (lf 61029808136231) (lf 61029808136231)) (lf 123151744958471))) (node (node (node (lf 1597603) (lf 8053538823) (lf 1597603) (lf 1597603)) (node (lf 1351817) (lf 100062269489206) (lf 1351817) (lf 1351817)) (node (lf 114912724082885) (lf 7674638242969750470664) (lf 114912724082885) (lf 114912724082885)) (node (lf 3449251) (lf 891820490707484740) (lf 3449251) (lf 3449251))) (node (node (lf 7527046286980976582794) (lf 98964099989528) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369129474381430800) (lf 981890278728876096) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698602707) (lf 936849886958714892) (lf 14698602707) (lf 14698602707)) (lf 3375413)) (node (node (lf 117110136283283) (lf 819740901202378780) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 1103458883646619656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 720660612841160726) (lf 14832804045) (lf 14832804045)) (lf 3285391)) (node (node (lf 2080595991) (lf 963864884968865836) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 828739306377019400) (lf 15235342531) (lf 15235342531)) (node (lf 630829) (lf 882796797167697958) (lf 630829) (lf 630829)) (lf 85765799510023))) (node (node (node (lf 10000375941) (lf 112159515033676) (lf 10000375941) (lf 10000375941)) (node (lf 95668988559498) (lf 981884781439172662) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465223) (lf 7674737322161552801800) (lf 5436465223) (lf 5436465223)) (lf 3211535)) (node (node (lf 1695919) (lf 105560230330392) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 116556286296136) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 747685509006147604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3506497)) (node (node (lf 84023517546404981246148614) (lf 864776898415689756) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953559197) (lf 1103463281961631756) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 7674584207470803320854) (lf 15101321431) (lf 15101321431)) (lf 3539321)) (node (node (lf 2617548835) (lf 8264961099116549947444) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 8781316786604770230280) (lf 112163408068740) (lf 112163408068740)) (node (lf 811059) (lf 891820489096872004) (lf 811059) (lf 811059)) (lf 954857688062918700))) (node (node (node (lf 40133852209157) (lf 123154631262304) (lf 40133852209157) (lf 40133852209157)) (node (lf 103915728511117) (lf 7114129466) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 7674512144379207122956) (lf 14966972615) (lf 14966972615)) (lf 3424537)) (node (node (lf 11879587985) (lf 117654858416152) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 981896877006602316) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 828753600833699860) (lf 122609976533143) (lf 122609976533143)) (lf 3244363)) (node (node (lf 85232590957989897410068490) (lf 981870487385358364) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 134704134357072) (lf 12953575599) (lf 12953575599)) (node (lf 123710025113761) (lf 999900282413105174) (lf 123710025113761) (lf 123710025113761)) (lf 94567328481304)) (node (node (lf 10773132750418740527108) (lf 864790091347263540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117661100425350) (lf 8191047997842755108872) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121147495) (lf 6494019617145101828134) (lf 8121147495) (lf 8121147495)) (lf 98965375107124)))) (node (node (node (node (lf 1138821) (lf 100062269456395) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 981883681659109428) (lf 12416508069) (lf 12416508069)) (node (lf 120410416439491) (lf 7231871349203642138632) (lf 120410416439491) (lf 120410416439491)) (node (lf 16510730462) (lf 891813892698193962) (lf 16510730462) (lf 16510730462))) (node (node (lf 81000834017453136196747268) (lf 981879282806915096) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819243183) (lf 105559827742784) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 828753600296828940) (lf 1728595) (lf 1728595)) (lf 3260711)) (node (node (lf 7748434236364146507923) (lf 6715425576528734748700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1008926170144309338) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867210) (lf 999900282278887444) (lf 999920078253867210) (lf 999920078253867210)) (lf 3318163)) (node (node (lf 103914654638229) (lf 864785693166534700) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 1103503967650562116) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 6494019610548032061466) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 9060532248))) (node (node (node (lf 2483101701) (lf 105562176553024) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 864791190724673590) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 121509793849485) (lf 891813890416492552) (lf 121509793849485) (lf 121509793849485)) (node (lf 3211529) (lf 909835988728627270) (lf 3211529) (lf 3211529))) (node (node (lf 253963) (lf 100062672109592) (lf 253963) (lf 253963)) (node (lf 12953460911) (lf 1008911876761583680) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 6124994653782087483412) (lf 14698569875) (lf 14698569875)) (lf 3522869)) (node (node (lf 810733704834072708) (lf 954848888547131420) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 1103472077786349576) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 738678309885607958) (lf 1826911) (lf 1826911)) (lf 3359091)) (node (node (lf 6375596055) (lf 981879284820557868) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 5534689829625983565832) (lf 1613893) (lf 1613893)) (node (lf 1648378493627121710) (lf 891806195445710890) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 954848892238331932))) (node (node (node (lf 13221666949) (lf 116557293224020) (lf 13221666949) (lf 13221666949)) (node (lf 3288703019) (lf 100062404050998) (lf 3288703019) (lf 3288703019)) (node (lf 6375989323) (lf 5534689831825006821388) (lf 6375989323) (lf 6375989323)) (lf 3326223)) (node (node (lf 3288473613) (lf 8053653528) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 119853881704520) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672278) (lf 882793497827508244) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3342661)) (node (node (lf 963870385950048390) (lf 8043699236229295472668) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864795044384964764) (lf 134702523645972) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14967070927) (lf 7674593214670058078230) (lf 14967070927) (lf 14967070927)) (lf 3383707)) (node (node (lf 11476967587) (lf 864790088797077556) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 6493929528659879837704) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007251) (lf 909835987118014534) (lf 2007251) (lf 2007251)) (lf 981879286095626284))) (node (node (node (lf 9740205138888510980100) (lf 9329000548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123788) (lf 112157300195386) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535523156041) (lf 6051207673089068548108) (lf 44535523156041) (lf 44535523156041)) (lf 3195163)) (node (node (lf 1204243) (lf 123152013983768) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 112158239916108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034138836) (lf 7674593213570546450452) (lf 15034138836) (lf 15034138836)) (lf 3178833)) (node (node (lf 119857237680266) (lf 1008892085283848220) (lf 119857237680266) (lf 119857237680266)) (node (lf 175926223028272) (lf 1103496268921569316) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101206689) (lf 7674728322658879438870) (lf 15101206689) (lf 15101206689)) (lf 100064886702104)) (node (node (lf 12148056227) (lf 98963160629300) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 792721504474628104) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798647) (lf 855785095410728998) (lf 7986798647) (lf 7986798647)) (lf 954862086377865268))))) (node (node (node (node (node (lf 155653) (lf 98965107032116) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 918833287144243252) (lf 1368103) (lf 1368103)) (node (lf 1477224663142137864) (lf 936836692550746120) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 25233924214) (lf 999900283486847014) (lf 25233924214) (lf 25233924214))) (node (node (lf 221195) (lf 9060679786) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 117654455763002) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 7674521151578461880332) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3375389)) (node (node (lf 3422740499) (lf 8053882904) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 1008922871877861460) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 7231889370199221420052) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 1279038238836817932) (lf 85769960898588) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 1103489672657010736) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 738678310154043418) (lf 6913024067) (lf 6913024067)) (lf 112159246352408))) (node (node (node (lf 1335431) (lf 100064887242806) (lf 1335431) (lf 1335431)) (node (lf 1515687) (lf 98963160858676) (lf 1515687) (lf 1515687)) (node (lf 981897982089117834) (lf 828755799051681800) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3187075) (lf 936849889374634032) (lf 3187075) (lf 3187075))) (node (node (lf 112711552868493) (lf 864790088797028376) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 8265096213702441074752) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 7674611223571009454092) (lf 6107586627) (lf 6107586627)) (lf 3244331)) (node (node (lf 46732801155093) (lf 8264952078723155656732) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 119854821359706) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 7674728321559367811092) (lf 15101305051) (lf 15101305051)) (lf 3490145)) (node (node (lf 121506572181645) (lf 7896125292435443646508) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644359235) (lf 5534653800828964536328) (lf 6644359235) (lf 6644359235)) (node (lf 7181262891) (lf 999900282681540634) (lf 7181262891) (lf 7181262891)) (lf 8053260299))) (node (node (node (lf 2483200005) (lf 117656804573256) (lf 2483200005) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 918834386655871030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769924) (lf 7231979435594699227144) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3178765) (lf 999913478834339920) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 6711361560) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 105561170198592) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 7674521155976508391444) (lf 186922681532436) (lf 186922681532436)) (lf 3162431)) (node (node (lf 1237015) (lf 85769020981276) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1103486371437723656) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 882793497961725974) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3252619)) (node (node (lf 123708011454609) (lf 94566053871660) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 6493920521460625080328) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958065) (lf 104465953980478) (lf 1958065) (lf 1958065)) (lf 85771236081692))) (node (node (node (lf 319495) (lf 117657073172566) (lf 319495) (lf 319495)) (node (lf 3288702989) (lf 954868679756480570) (lf 3288702989) (lf 3288702989)) (node (lf 14027448523) (lf 6272559594774731063308) (lf 14027448523) (lf 14027448523)) (lf 3162391)) (node (node (lf 9731940489) (lf 112157300195352) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 8053932104) (lf 12282388627) (lf 12282388627)) (node (lf 14967038151) (lf 1071944682177413140) (lf 14967038151) (lf 14967038151)) (lf 3293511)) (node (node (lf 153933305774088) (lf 954848889621086236) (lf 153933305774088) (lf 153933305774088)) (node (lf 35738356211743) (lf 1103489670912180246) (lf 35738356211743) (lf 35738356211743)) (node (lf 23623114846) (lf 7305703369191469744150) (lf 23623114846) (lf 23623114846)) (lf 112159246352395)) (node (node (lf 15235080355) (lf 98962892079156) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 7674521149379438624776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795)) (lf 94567328940076)))) (node (node (node (node (lf 286731) (lf 98965107179572) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 954862084163272756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 6493992579054663139336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007261) (lf 7674728331454972461094) (lf 2007261) (lf 2007261))) (node (node (lf 1269899) (lf 864776894657298456) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 123152013983802) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 6493947545257412608012) (lf 14027448525) (lf 14027448525)) (lf 3522845)) (node (node (lf 12013707411) (lf 6715389547731715719196) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 981902373356781654) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 7305703368091958116372) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3539285)) (node (node (lf 156132597465100) (lf 810742498980167724) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115557105825) (lf 134703463465030) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778560549) (lf 101165808435226) (lf 6778560549) (lf 6778560549)) (lf 119852807421959))) (node (node (node (lf 1597579) (lf 6711361547) (lf 1597579) (lf 1597579)) (node (lf 1450149) (lf 864791188308705334) (lf 1450149) (lf 1450149)) (node (lf 42336231399437) (lf 828759097586614280) (lf 42336231399437) (lf 42336231399437)) (node (lf 3260675) (lf 8191246178216592326704) (lf 3260675) (lf 3260675))) (node (node (lf 6346382602072256233604) (lf 98962757812248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 963875880085143616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 882806691430170636) (lf 14698586323) (lf 14698586323)) (lf 3211569)) (node (node (lf 83418980732527781374738436) (lf 810733702887145500) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 8053899364) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 8191246162823429537812) (lf 15101305045) (lf 15101305045)) (lf 3457383)) (node (node (lf 8117414157133615939724) (lf 918828890037256236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235326147) (lf 6124949611188743929864) (lf 15235326147) (lf 15235326147)) (node (lf 876589) (lf 891802896910827556) (lf 876589) (lf 876589)) (lf 810733703893778460))) (node (node (node (lf 10000343173) (lf 9060679752) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 963870382929657910) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989720716) (lf 7674728314962298044424) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3293453) (lf 8191246189211708604484) (lf 3293453) (lf 3293453))) (node (node (lf 1695883) (lf 954868679756480536) (lf 1695883) (lf 1695883)) (node (lf 1450129) (lf 112158239719496) (lf 1450129) (lf 1450129)) (node (lf 14832804037) (lf 828747003763834900) (lf 14832804037) (lf 14832804037)) (lf 3375425)) (node (node (lf 47832447000599) (lf 8265006121918684200988) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414162721943142426) (lf 1103496267042521096) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 6272631657866327261206) (lf 123710025195735) (lf 123710025195735)) (lf 3449251)) (node (node (lf 1008911880453062800) (lf 7084369478396991160372) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 117111747289221) (lf 7453151213295266594824) (lf 117111747289221) (lf 117111747289221)) (node (lf 974931) (lf 114361558630480) (lf 974931) (lf 974931)) (lf 94567060160556))) (node (node (node (lf 1368199) (lf 119855828107354) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 105561169854522) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 7231790286609372577804) (lf 13893198023) (lf 13893198023)) (lf 3293463)) (node (node (lf 10805715081) (lf 116555078336536) (lf 10805715081) (lf 10805715081)) (node (lf 169328347856916) (lf 954875279242330188) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430036119) (lf 7674584206371291693076) (lf 14430036119) (lf 14430036119)) (lf 3490121)) (node (node (lf 50031738724379) (lf 8043744272225569259548) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732412989545260630046) (lf 16443179168) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321437) (lf 891813891356016662) (lf 15101321437) (lf 15101321437)) (lf 85763786211339)) (node (node (lf 55528894275619) (lf 8043645206227906461748) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 7231817306008113594376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007253) (lf 7305766427282834440228) (lf 2007253) (lf 2007253)) (lf 94567060668460)))) (node (node (node (node (lf 548899) (lf 981884783653765174) (lf 548899) (lf 548899)) (node (lf 12282355879) (lf 963869283418030132) (lf 12282355879) (lf 12282355879)) (node (lf 113813212455107) (lf 6272640657369000624136) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577847487) (lf 828759099868315690) (lf 16577847487) (lf 16577847487))) (node (node (lf 80999653353768227677749252) (lf 85768752300056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 8053882938) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 891800696545394700) (lf 14027432081) (lf 14027432081)) (lf 3162407)) (node (node (lf 14161207443) (lf 774704904525938716) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 117655798054998) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350171) (lf 891813891221798932) (lf 122610379350171) (lf 122610379350171)) (lf 3391835)) (node (node (lf 121506840682651) (lf 94564711350316) (lf 121506840682651) (lf 121506840682651)) (node (lf 869299194305052832) (lf 1103496270666399806) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 65427854647335) (lf 6493992588950267789338) (lf 65427854647335) (lf 65427854647335)) (lf 123154362794008))) (node (node (node (lf 7158066364012550996100) (lf 9060679738) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515697) (lf 100062403706934) (lf 1515697) (lf 1515697)) (node (lf 121510062301387) (lf 8191147077034557440008) (lf 121510062301387) (lf 121510062301387)) (node (lf 3514795) (lf 909834889216999492) (lf 3514795) (lf 3514795))) (node (node (lf 139275) (lf 100059450884120) (lf 139275) (lf 139275)) (node (lf 106114751783085) (lf 981890278997311552) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 7674728317161321299980) (lf 14430134467) (lf 14430134467)) (lf 3391797)) (node (node (lf 117108525670533) (lf 819740902141902876) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 1103463281693196296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 6272586621870053474326) (lf 14832803997) (lf 14832803997)) (lf 3309935)) (node (node (lf 4228112411) (lf 963864885371519020) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 7231754255613330292744) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 891803996422455334) (lf 1957999) (lf 1957999)) (lf 85771235573788))) (node (node (node (lf 11074117765) (lf 1008922873824018516) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 981884782378696758) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 8191246156226359771144) (lf 6376005711) (lf 6376005711)) (lf 3244303)) (node (node (lf 927837190414745734) (lf 105561169854488) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3959857203) (lf 117654455763016) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 765699907515662356) (lf 1761367) (lf 1761367)) (lf 3522881)) (node (node (lf 84023517546408279781031942) (lf 85768618442780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 134702523580428) (lf 12685058221) (lf 12685058221)) (node (lf 15101321423) (lf 828753600967917590) (lf 15101321423) (lf 15101321423)) (lf 3187075)) (node (node (lf 2885984291) (lf 819754094939258932) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 720658412878348296) (lf 116561454579844) (lf 116561454579844)) (node (lf 679987) (lf 936856485370658884) (lf 679987) (lf 679987)) (lf 954857688331354156))) (node (node (node (lf 40133852274697) (lf 123154362843232) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460010125) (lf 8053653562) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 8191020978444014092300) (lf 16040714439) (lf 16040714439)) (lf 3490073)) (node (node (lf 14027071633) (lf 1008926169741606936) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 1008918473428697164) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 7231871355800711905300) (lf 135804653068439) (lf 135804653068439)) (lf 3260747)) (node (node (lf 120407060603027) (lf 981870487519576092) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292335) (lf 134705073881182) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 1071957876451164182) (lf 15101305041) (lf 15101305041)) (lf 98965106622488)) (node (node (lf 10773348923200854310916) (lf 864790091615698996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117661570228358) (lf 738678308946083848) (lf 117661570228358) (lf 117661570228358)) (node (lf 8121147479) (lf 828755801064947750) (lf 8121147479) (lf 8121147479)) (lf 98965106786356)))) (node (node (node (node (lf 1204357) (lf 100062672109575) (lf 1204357) (lf 1204357)) (node (lf 1368229) (lf 981883681927544884) (lf 1368229) (lf 1368229)) (node (lf 8043708269824413548682) (lf 7305658325498614562824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16510730430) (lf 909828291207708714) (lf 16510730430) (lf 16510730430))) (node (node (lf 95117487743109) (lf 94564711235608) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 105560230395968) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 7305658327697637818380) (lf 5839167571) (lf 5839167571)) (lf 3309863)) (node (node (lf 1220629) (lf 810733698726395932) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1008926170412744794) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867162) (lf 1071957876316946452) (lf 999920078253867162) (lf 999920078253867162)) (lf 3342687)) (node (node (lf 121506840682645) (lf 864785693569187884) (lf 121506840682645) (lf 121506840682645)) (node (lf 4765294659) (lf 1103496271203270726) (lf 4765294659) (lf 4765294659)) (node (lf 7449960523) (lf 7010528444612839030810) (lf 7449960523) (lf 7449960523)) (lf 9060565016))) (node (node (node (lf 4630585349) (lf 963875882433953856) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 864791191127326774) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 909828288926007304) (lf 121510062301381) (lf 121510062301381)) (node (lf 3227913) (lf 936857586492899398) (lf 3227913) (lf 3227913))) (node (node (lf 385055) (lf 100063611633688) (lf 385055) (lf 385055)) (node (lf 12953460909) (lf 105559962189888) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 6272568606372032331796) (lf 1744981) (lf 1744981)) (lf 3359031)) (node (node (lf 954848892909928580) (lf 981870486714007580) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639157) (lf 1103473177297993736) (lf 12416639157) (lf 12416639157)) (node (lf 53332690034775) (lf 747685509140365334) (lf 53332690034775) (lf 53332690034775)) (lf 3391859)) (node (node (lf 6375858207) (lf 1008900881242652716) (lf 6375858207) (lf 6375858207)) (node (lf 46734143692867) (lf 5682263782215928414216) (lf 46734143692867) (lf 46734143692867)) (node (lf 1648378493358686254) (lf 101166882226224) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 85770967482396))) (node (node (node (lf 13221798021) (lf 116557561659476) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 100062672486454) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 5682263784414951669772) (lf 7449731147) (lf 7449731147)) (lf 3178773)) (node (node (lf 5435957261) (lf 954875276826345496) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 119854821228616) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 891800697082265620) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162439)) (node (node (lf 117659959222406) (lf 918820092602056732) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564735) (lf 1103489670777962516) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 6494019608349008805910) (lf 14967038159) (lf 14967038159)) (lf 9059893259)) (node (node (lf 12013838499) (lf 918833285130829876) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 828744803935240200) (lf 56629748359235) (lf 56629748359235)) (node (lf 2007219) (lf 936857584882286662) (lf 2007219) (lf 2007219)) (lf 1008900883591462956))) (node (node (node (lf 9740205143286557491204) (lf 9060679780) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 846771849111306380) (lf 112158239719482) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 6272568601973985820684) (lf 53331750412361) (lf 53331750412361)) (lf 3244315)) (node (node (lf 1543675923) (lf 123152148201496) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 112158239965260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15034138836) (lf 8781397857995132813332) (lf 15034138836) (lf 15034138836)) (lf 3211601)) (node (node (lf 981870491076804746) (lf 1008892085552283676) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 21475369022) (lf 134702523793446) (lf 21475369022) (lf 21475369022)) (node (lf 1013431976714698912) (lf 8781532967083465801750) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9060171800)) (node (node (lf 12148121765) (lf 98964100153396) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 101165808287752) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 882806693175001126) (lf 7986667575) (lf 7986667575)) (lf 981883684142137396))))) (node (node (node (node (node (lf 286725) (lf 98963160465415) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 918833288083767348) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 999887087334047752) (lf 1663051) (lf 1663051)) (node (lf 25233924214) (lf 1071957877524906022) (lf 25233924214) (lf 25233924214))) (node (node (lf 352267) (lf 8053932043) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 117654858416186) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 720660612170072076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3391773)) (node (node (lf 5570224147) (lf 7114375192) (lf 5570224147) (lf 5570224147)) (node (lf 34638307680295) (lf 116555346903124) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905947) (lf 828759098391920660) (lf 52232909905947) (lf 52232909905947)) (lf 3391829)) (node (node (lf 156132597514260) (lf 7527082324569524437036) (lf 156132597514260) (lf 156132597514260)) (node (lf 106115691389089) (lf 1103490772168654896) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459523) (lf 747685509408800794) (lf 7181459523) (lf 7181459523)) (lf 116557292929048))) (node (node (node (lf 1597575) (lf 9060286522) (lf 1597575) (lf 1597575)) (node (lf 1368201) (lf 98964100382772) (lf 1368201) (lf 1368201)) (node (lf 1679437) (lf 7305676339897124077576) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 7305766433879904206896) (lf 3195139) (lf 3195139))) (node (node (lf 112710479093893) (lf 98960878764056) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 954868680830386240) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 828759097855049740) (lf 6107586579) (lf 6107586579)) (lf 3260715)) (node (node (lf 29139004465157) (lf 810733701544968220) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642742935) (lf 123152416669792) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853205) (lf 8781532965983954173972) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 8043699245025388494892) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277955) (lf 5682227753418909384712) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 7305793443383040573466) (lf 61030076604459) (lf 61030076604459)) (lf 9329115160))) (node (node (node (lf 4630683653) (lf 9060515912) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 954863183272247350) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 7305766411889671651336) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3195149) (lf 1071971072872398928) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 6845579288) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 981896874993221704) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 6051225691885624573972) (lf 14295916741) (lf 14295916741)) (lf 3277119)) (node (node (lf 30238247673875) (lf 85769960505372) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414164371814629418) (lf 1103489669972656136) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913153249393756454942) (lf 891800697216483350) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375481)) (node (node (lf 105563922071696) (lf 94565114363948) (lf 105563922071696) (lf 105563922071696)) (node (lf 55531042086981) (lf 828743704423596040) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040730801) (lf 107764488863812) (lf 16040730801) (lf 16040730801)) (lf 810742499986800684))) (node (node (node (lf 581639) (lf 117656804851798) (lf 581639) (lf 581639)) (node (lf 3020201997) (lf 1008911876090232890) (lf 3020201997) (lf 3020201997)) (node (lf 14027448519) (lf 6493920523659648335884) (lf 14027448519) (lf 14027448519)) (lf 3211543)) (node (node (lf 10805715085) (lf 112158239719448) (lf 10805715085) (lf 10805715085)) (node (lf 819754100241744018) (lf 8265096220299510841420) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577716439) (lf 6272631656766815633428) (lf 16577716439) (lf 16577716439)) (lf 3342663)) (node (node (lf 1269787) (lf 954848889755303964) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 1103496267982045206) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556818512) (lf 7674638250666331865110) (lf 193520556818512) (lf 193520556818512)) (lf 117656804573195)) (node (node (lf 12013887651) (lf 98963160514612) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 8191029983444245594120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 7305658340891777351716) (lf 1859763) (lf 1859763)) (lf 94565113888775)))) (node (node (node (node (lf 548875) (lf 98965375615028) (lf 548875) (lf 548875)) (node (lf 10847144912193109417990) (lf 954862085102796852) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 828752500516749320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007229) (lf 7453376409769309945894) (lf 2007229) (lf 2007229))) (node (node (lf 1400971) (lf 981870486713761816) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 123152416636986) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 765699906978791436) (lf 15101206735) (lf 15101206735)) (lf 3178789)) (node (node (lf 14161191059) (lf 774704901707366428) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 981902374564741206) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558297154224275482) (lf 7674638249566820237332) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359063)) (node (node (lf 88521223397525) (lf 819749696892747820) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288670369) (lf 134704134553680) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603336999258325028) (lf 882793498230161434) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 119855827861528))) (node (node (node (lf 1335443) (lf 7114014731) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 918834384642457654) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 7231916385199915925512) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293443) (lf 891817192172601406) (lf 3293443) (lf 3293443))) (node (node (lf 7526974222789667537028) (lf 98962892029976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369129474381430828) (lf 963875880487796800) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916739) (lf 891813890684928012) (lf 14295916739) (lf 14295916739)) (lf 3244337)) (node (node (lf 83418980840614172431630340) (lf 819740897981153308) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 8053932132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 7674755343157132083220) (lf 15101305037) (lf 15101305037)) (lf 3162479)) (node (node (lf 8117414155484147122316) (lf 954857685714108460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 6272523563778688778248) (lf 13624729795) (lf 13624729795)) (node (lf 827469) (lf 936838893184614436) (lf 827469) (lf 827469)) (lf 810733704162213916))) (node (node (node (lf 11074084997) (lf 963882479503720524) (lf 11074084997) (lf 11074084997)) (node (lf 95669055742090) (lf 981884781036519478) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695823) (lf 8191237149027105013768) (lf 1695823) (lf 1695823)) (node (lf 3326221) (lf 8191291225207982391364) (lf 3326221) (lf 3326221))) (node (node (lf 1433735) (lf 981890277923356696) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 116554944118856) (lf 12953460881) (lf 12953460881)) (node (lf 14832803989) (lf 7305604288900155785236) (lf 14832803989) (lf 14832803989)) (lf 3408193)) (node (node (lf 84022336846697872777953286) (lf 864776897073512476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559221) (lf 1103503963624030216) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195727) (lf 6493992586751244533782) (lf 123710025195727) (lf 123710025195727)) (lf 3473785)) (node (node (lf 123158188531856) (lf 7527091336166825705524) (lf 123158188531856) (lf 123158188531856)) (node (lf 116561924366530) (lf 7674512142180183867400) (lf 116561924366530) (lf 116561924366530)) (node (lf 974899) (lf 122058140024926) (lf 974899) (lf 974899)) (lf 94567328596012))) (node (node (node (lf 1630343) (lf 119856096542810) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 112155286896698) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 7305577262904345001996) (lf 14966972619) (lf 14966972619)) (lf 3326231)) (node (node (lf 11879456905) (lf 116555346771992) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 963882477557563468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577650839) (lf 6272640663966070390804) (lf 16577650839) (lf 16577650839)) (lf 3162443)) (node (node (lf 85231410240267290920763402) (lf 963856088875843612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 134703329050692) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321425) (lf 909828289865531414) (lf 15101321425) (lf 15101321425)) (lf 85771235328024)) (node (node (lf 55528894341157) (lf 8265006135112823734324) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 7305604282303086018568) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007221) (lf 7674728330355460833316) (lf 2007221) (lf 2007221)) (lf 94567329103916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381149601846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 8265123228703135580212) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 6494001586253917896712) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577716415) (lf 7010555475006696325162) (lf 16577716415) (lf 16577716415))) (node (node (lf 81000833945388945089052676) (lf 85769020735512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 7114375226) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 936836692819181580) (lf 15101206673) (lf 15101206673)) (lf 3211559)) (node (node (lf 12013756563) (lf 774704904928591900) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 117655798104150) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 909828289731313684) (lf 122610245066907) (lf 122610245066907)) (lf 3440987)) (node (node (lf 103914386186389) (lf 94565114003500) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194036617376) (lf 1103490773510832196) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13208400242012121219142) (lf 6272640667264605274138) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 123151744958475))) (node (node (node (lf 872488965) (lf 8053538827) (lf 872488965) (lf 872488965)) (node (lf 1450121) (lf 100062672142390) (lf 1450121) (lf 1450121)) (node (lf 114912724082829) (lf 855785093397463048) (lf 114912724082829) (lf 114912724082829)) (node (lf 3383707) (lf 936856486981271620) (lf 3383707) (lf 3383707))) (node (node (lf 253969) (lf 1008906378532012056) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 981890279936835648) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 5682272796012252938260) (lf 14430134419) (lf 14430134419)) (lf 3424565)) (node (node (lf 117110136348821) (lf 864776894657544220) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 1103464381204840456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 828747003898052630) (lf 14832738461) (lf 14832738461)) (lf 3342703)) (node (node (lf 6375596059) (lf 981879283478380588) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 7305541231908302716936) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833839) (lf 936839992696242214) (lf 61030076833839) (lf 61030076833839)) (lf 85770967253020))) (node (node (node (lf 13221601413) (lf 116557293076564) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1008906378800791606) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 7674755336560062316552) (lf 7449747535) (lf 7449747535)) (lf 3260687)) (node (node (lf 1187857) (lf 6711476248) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 117654858416200) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 792721505279934484) (lf 52232641372183) (lf 52232641372183)) (lf 3547567)) (node (node (lf 100065692762246) (lf 85769021095964) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685058205) (lf 134700913033236) (lf 12685058205) (lf 12685058205)) (node (lf 122610245099727) (lf 7231871356900223533078) (lf 122610245099727) (lf 122610245099727)) (lf 3219847)) (node (node (lf 2886000675) (lf 819754095073476660) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 6051207670890045292552) (lf 116561924366468) (lf 116561924366468)) (node (lf 1666396739890462770) (lf 999906880153960516) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963864887317676076))) (node (node (node (lf 9739988966106397196292) (lf 123154362990688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 846773498580123812) (lf 954875276826345530) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040845519) (lf 8781316788803793485836) (lf 16040845519) (lf 16040845519)) (lf 3522841)) (node (node (lf 14027202705) (lf 119853479051288) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 1008918473831350348) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 7305658332095684329492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293515)) (node (node (lf 85772310036618) (lf 981870488727535644) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550638) (lf 134706147623022) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101304993) (lf 7305766419586253045782) (lf 15101304993) (lf 15101304993)) (lf 98965375057944)) (node (node (lf 10773348927598900822020) (lf 918833285130944564) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 963883583311200390) (lf 747685508200841224) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121147447) (lf 828759099599880230) (lf 8121147447) (lf 8121147447)) (lf 918833289358835764)))) (node (node (node (node (lf 1335429) (lf 100064618692662) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 981883682867068980) (lf 12416589991) (lf 12416589991)) (node (lf 927853687049044106) (lf 7674593206973476683784) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16510599358) (lf 936849888971980842) (lf 16510599358) (lf 16510599358))) (node (node (lf 112709673787525) (lf 94565113888792) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 918839883811356736) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 6494019602851450667020) (lf 6107603027) (lf 6107603027)) (lf 3326247)) (node (node (lf 29139004465171) (lf 7084360458003596869660) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 1008926171352268890) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253801626) (lf 7674701299961603538964) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375457)) (node (node (lf 103914654638221) (lf 918828887084433452) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033730115) (lf 1103503967784779846) (lf 5033730115) (lf 5033730115)) (node (lf 7449960491) (lf 891813891624452122) (lf 7449960491) (lf 7449960491)) (lf 9329000472))) (node (node (node (lf 1409392645) (lf 1008911878707740736) (lf 1409392645) (lf 1409392645)) (node (lf 58826892337187) (lf 100062269603894) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724033677) (lf 936849886690279432) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260681) (lf 999907981276201030) (lf 3260681) (lf 3260681))) (node (node (lf 647199) (lf 105557411708952) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 105560230625344) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 828744804740546580) (lf 186922681647172) (lf 186922681647172)) (lf 3359035)) (node (node (lf 954862087519248530) (lf 1008892084880883740) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526455) (lf 1103475376321282056) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034767) (lf 765699907649880086) (lf 53332690034767) (lf 53332690034767)) (lf 3424627)) (node (node (lf 106113677893777) (lf 1008900881645305900) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412128323) (lf 720657313366704136) (lf 46734412128323) (lf 46734412128323)) (node (lf 1958095) (lf 882802294725836848) (lf 1958095) (lf 1958095)) (lf 85770967498780))) (node (node (node (lf 1105927) (lf 981902375571374166) (lf 1105927) (lf 1105927)) (node (lf 3020251173) (lf 100063612010550) (lf 3020251173) (lf 3020251173)) (node (lf 6375989319) (lf 720657313635139596) (lf 6375989319) (lf 6375989319)) (lf 3195157)) (node (node (lf 3288473609) (lf 963882476215304216) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 123152013983816) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248573974) (lf 909815095591780372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211591)) (node (node (lf 13745439023113) (lf 918820093004709916) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 1103490770289606676) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708973774) (lf 828755799991205910) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 94567060045835)) (node (node (lf 15235063971) (lf 981883680853540916) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 7010438362724686807048) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023651) (lf 999907979665588294) (lf 2023651) (lf 2023651)) (lf 1008900883859898412))) (node (node (node (lf 9740205143287027277830) (lf 8053882891) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 846773498580074636) (lf 116554944118842) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750395977) (lf 6493929530858903093260) (lf 53331750395977) (lf 53331750395977)) (lf 3277083)) (node (node (lf 1812111379) (lf 123153356161048) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 963886876543598676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1753300) (lf 6494019607249497178132) (lf 1753300) (lf 1753300)) (lf 3244369)) (node (node (lf 119857170497674) (lf 85769021325340) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926223028272) (lf 1103489671985922086) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 7453376400973216923670) (lf 6913040483) (lf 6913040483)) (lf 9328607256)) (node (node (lf 11611185285) (lf 7896125296833490157620) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 882793497022201864) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023639) (lf 891813892429758502) (lf 2023639) (lf 2023639)) (lf 1008905281637974068))))) (node (node (node (node (node (lf 548869) (lf 98965107064884) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 954862083760619572) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 6125057697579801018376) (lf 58829979623499) (lf 58829979623499)) (node (lf 25233924214) (lf 7305766428382346068006) (lf 25233924214) (lf 25233924214))) (node (node (lf 614411) (lf 9329115242) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 119853479051322) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 6051225687487578062860) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3440925)) (node (node (lf 10134659219) (lf 8053899288) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 116556286427220) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 7010555462912068419604) (lf 52232909840411) (lf 52232909840411)) (lf 3424597)) (node (node (lf 156132597514252) (lf 810742497637990444) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691323553) (lf 1103496269726875696) (lf 106115691323553) (lf 106115691323553)) (node (lf 15235301538) (lf 765699907918315546) (lf 15235301538) (lf 15235301538)) (lf 116557561364504))) (node (node (node (lf 1204363) (lf 112155286781959) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 98963160875060) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921925) (lf 7453250292487068925960) (lf 44535388921925) (lf 44535388921925)) (node (lf 3227907) (lf 7674728336952530599984) (lf 3227907) (lf 3227907))) (node (node (lf 112711552835717) (lf 918833285130780696) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 954868681233039424) (lf 16040583343) (lf 16040583343)) (node (lf 102157552558725185994768402) (lf 7010555458514021908492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3309867)) (node (node (lf 46732801187861) (lf 810733701679185948) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 123153356193888) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853197) (lf 7453376399873705295892) (lf 14832853197) (lf 14832853197)) (lf 3391845)) (node (node (lf 8117288054694580748428) (lf 918828888695078956) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713411) (lf 720652915320127496) (lf 13624713411) (lf 13624713411)) (node (lf 876645) (lf 7674728324857902694426) (lf 876645) (lf 876645)) (lf 774704906874748956))) (node (node (node (lf 4630814725) (lf 9328951368) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 954863183674900534) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989769868) (lf 8191210127429340741640) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 7114014744) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 112156897542216) (lf 12953460881) (lf 12953460881)) (node (lf 14295916693) (lf 6272586620770541846548) (lf 14295916693) (lf 14295916693)) (lf 3309887)) (node (node (lf 30238650343447) (lf 7822284264148849655836) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371814629402) (lf 1103490769484300296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393488019486) (lf 936836693490270230) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3408249)) (node (node (lf 123156108116112) (lf 94566053920812) (lf 123156108116112) (lf 123156108116112)) (node (lf 97926090784102505085681668) (lf 7231790284410349322248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1712305) (lf 108864000491590) (lf 1712305) (lf 1712305)) (lf 810742500255236140))) (node (node (node (lf 1122439) (lf 117657073287254) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 105559961894970) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 828743704692031500) (lf 14966989007) (lf 14966989007)) (lf 3227927)) (node (node (lf 11879456909) (lf 981901273039798296) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 954875277900152908) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 6493992585651732906004) (lf 14967038103) (lf 14967038103)) (lf 3424585)) (node (node (lf 32437673631771) (lf 954848890023739420) (lf 32437673631771) (lf 32437673631771)) (node (lf 96111964126363120197550110) (lf 134701181567012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818512) (lf 855785094336987158) (lf 193520556818512) (lf 193520556818512)) (lf 85763786211335)) (node (node (lf 15235113123) (lf 98964100038708) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 720660611901636616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1728691) (lf 828755800930730020) (lf 1728691) (lf 1728691)) (lf 94567060553772)))) (node (node (node (node (lf 286739) (lf 100064886734902) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 8043744285419708792884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 7305649318299359805448) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1810621) (lf 7674737338654227218470) (lf 1810621) (lf 1810621))) (node (node (lf 1663115) (lf 1008892084880637976) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 123153356161082) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 101165808320524) (lf 15101206733) (lf 15101206733)) (lf 3195173)) (node (node (lf 10403111059) (lf 7084324429206577840156) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 1008923970986836054) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224209946) (lf 855785094202769428) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490135)) (node (node (lf 88521223397517) (lf 819749697295401004) (lf 88521223397517) (lf 88521223397517)) (node (lf 869299194305118384) (lf 134706147819630) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 56631493189671) (lf 891800697484918810) (lf 56631493189671) (lf 56631493189671)) (lf 119856096296984))) (node (node (node (lf 1597587) (lf 9329000506) (lf 1597587) (lf 1597587)) (node (lf 1515685) (lf 963870381587251254) (lf 1515685) (lf 1515685)) (node (lf 5436448781) (lf 7305703361494888349704) (lf 5436448781) (lf 5436448781)) (node (lf 3318163) (lf 936853188446388286) (lf 3318163) (lf 3318163))) (node (node (lf 7527046280383705464964) (lf 98963160465432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227842879504) (lf 981890278594658368) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 909828289194442764) (lf 14295916691) (lf 14295916691)) (lf 3309873)) (node (node (lf 83418980840616371454885892) (lf 819740900799725596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 8053932134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 8191291198819703324692) (lf 15101304989) (lf 15101304989)) (lf 3244399)) (node (node (lf 8117414157133615890572) (lf 954857686116761644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 6493884492663606050824) (lf 14161600707) (lf 14161600707)) (node (lf 827437) (lf 101166211137574) (lf 827437) (lf 827437)) (lf 819740903416971292))) (node (node (node (lf 13221568645) (lf 112159514984524) (lf 13221568645) (lf 13221568645)) (node (lf 94569476931722) (lf 981884781170737206) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465227) (lf 8781532959386884407304) (lf 5436465227) (lf 5436465227)) (node (lf 3162383) (lf 8191291226307494019142) (lf 3162383) (lf 3162383))) (node (node (lf 1695879) (lf 105559827677208) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 116555346772040) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 738678309751390228) (lf 14295802005) (lf 14295802005)) (lf 3440961)) (node (node (lf 84023517438318590189256710) (lf 864776897476165660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559213) (lf 1103512759717183496) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 7305649325995941199894) (lf 15101321435) (lf 15101321435)) (lf 3506553)) (node (node (lf 1335331) (lf 7896026217641687826484) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 8191020976244990836744) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811091) (lf 130854233047150) (lf 811091) (lf 811091)) (lf 918828891312324652))) (node (node (node (lf 1122313) (lf 123154362826848) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 6711476282) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 7453151215494289850380) (lf 16040714443) (lf 16040714443)) (lf 3408153)) (node (node (lf 14026940553) (lf 116556286296088) (lf 14026940553) (lf 14026940553)) (node (lf 169328347742228) (lf 981896876067078220) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976631495) (lf 6494001592850987663380) (lf 122609976631495) (lf 122609976631495)) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 963856089278496796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575607) (lf 134703463268422) (lf 12953575607) (lf 12953575607)) (node (lf 15101321377) (lf 936849887629803542) (lf 15101321377) (lf 15101321377)) (lf 94567060045848)) (node (node (lf 55528894275589) (lf 864790091213045812) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263053914246) (lf 7674539163777948139528) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023543) (lf 7674737337554715590692) (lf 2023543) (lf 2023543)) (lf 819754097556504628)))) (node (node (node (node (lf 1106053) (lf 100062269456391) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 981883681524891700) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 828753600028393480) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040845503) (lf 882806693443436586) (lf 16040845503) (lf 16040845503))) (node (node (lf 81000834017446539126980612) (lf 85769960259608) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8053932090) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 6272640659568023879692) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227943)) (node (node (lf 14161240211) (lf 774704905868115996) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1008926170010091610) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 936849887495585812) (lf 122610245001371) (lf 122610245001371)) (lf 3277151)) (node (node (lf 88521223348365) (lf 94566053527596) (lf 88521223348365) (lf 88521223348365)) (node (lf 869298094524989600) (lf 1103496271069052996) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13208400242012121219110) (lf 828753601236353050) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9060515864))) (node (node (node (lf 1409359877) (lf 9329115194) (lf 1409359877) (lf 1409359877)) (node (lf 1515657) (lf 100063611666486) (lf 1515657) (lf 1515657)) (node (lf 112713566560397) (lf 882806691161735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178761) (lf 1071964475802632260) (lf 3178761) (lf 3178761))) (node (node (lf 647185) (lf 100062269456408) (lf 647185) (lf 647185)) (node (lf 1450159) (lf 1008911876358930496) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 720658413683654676) (lf 14698569923) (lf 14698569923)) (lf 3506485)) (node (node (lf 117110136283269) (lf 918820090991296540) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 134700912934920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8265136760400524181660) (lf 7305604289999667413014) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3482023)) (node (node (lf 4228112407) (lf 981879283881033772) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 7674476113383164837896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503516619794991923246) (lf 101166479573034) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954848891969896476))) (node (node (node (lf 11074183301) (lf 116557561544788) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1008906379203444790) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8191291192222633558024) (lf 5302214727) (lf 5302214727)) (lf 3293455)) (node (node (lf 1140957193) (lf 7114129432) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 119853479051336) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672326) (lf 101165808386068) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227973)) (node (node (lf 117657878806662) (lf 85769960620060) (lf 117657878806662) (lf 117657878806662)) (node (lf 12684992669) (lf 1103475377126588436) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 7305658333195195957270) (lf 14967070935) (lf 14967070935)) (lf 3416479)) (node (node (lf 11208532131) (lf 819754095341912116) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 6124994647185017716744) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 1071964474192019524) (lf 2023669) (lf 2023669)) (lf 963864887586111532))) (node (node (node (lf 79791760533807327459983364) (lf 6845923339) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 112156897542202) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 720658413146783756) (lf 1712209) (lf 1712209)) (lf 3162395)) (node (node (lf 7674638256168252833928) (lf 119854821228568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973625493) (lf 112157300392012) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255893) (lf 7453232284685629177876) (lf 15101255893) (lf 15101255893)) (lf 3342667)) (node (node (lf 981870491076804746) (lf 1008892085149630492) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 134702523777060) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 7305793441184017317910) (lf 123709890896033) (lf 123709890896033)) (lf 100064618266648)) (node (node (lf 11611185315) (lf 98962757976116) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 765699906710355976) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798679) (lf 7305703377987562766374) (lf 7986798679) (lf 7986798679)) (lf 954862086109429812)))) (node (node (node (node (lf 1597573) (lf 100062672109579) (lf 1597573) (lf 1597573)) (node (lf 1450151) (lf 1008905279289163828) (lf 1450151) (lf 1450151)) (node (lf 981897982156300426) (lf 8191102041038283653128) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15973728446) (lf 882806693846089776) (lf 15973728446) (lf 15973728446))) (node (node (lf 95118293082253) (lf 94566053412888) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 918839884214009920) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 828755799320117260) (lf 5704933443) (lf 5704933443)) (lf 3162411)) (node (node (lf 29139004497941) (lf 7822230220953321111580) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 119853881786458) (lf 105015642841255) (lf 105015642841255)) (node (lf 990912328639266970) (lf 7305793440084505690132) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408225)) (node (node (lf 121506840682637) (lf 94564711465004) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 1103503968455868496) (lf 5033746499) (lf 5033746499)) (node (lf 7181459531) (lf 909828290133966874) (lf 7181459531) (lf 7181459531)) (lf 8053260295))) (node (node (node (lf 2483134469) (lf 105562445217856) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 100062672257078) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301325) (lf 999900281473581064) (lf 121510062301325) (lf 121510062301325)) (node (lf 3293449) (lf 1071965575314260038) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723245044590002182) (lf 116553870163992) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450157) (lf 105561170149440) (lf 1450157) (lf 1450157)) (node (lf 186922681647124) (lf 7010438369321756573716) (lf 186922681647124) (lf 186922681647124)) (lf 3391803)) (node (node (lf 954862087049461892) (lf 85768618328092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526453) (lf 1103478674856214536) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034719) (lf 792721505414152214) (lf 53332690034719) (lf 53332690034719)) (lf 3473779)) (node (node (lf 123705863938193) (lf 94564845912108) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412161093) (lf 6051198663690790535176) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958063) (lf 891809493980594224) (lf 1958063) (lf 1958063)) (lf 85770967531548))) (node (node (node (lf 73735) (lf 1008923973335646294) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 100062672502838) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 6051198665889813790732) (lf 7449731143) (lf 7449731143)) (lf 3227925)) (node (node (lf 5435957257) (lf 981896874993221656) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 7114358856) (lf 12148170899) (lf 12148170899)) (node (lf 14430134471) (lf 936836693356052500) (lf 14430134471) (lf 14430134471)) (lf 3227975)) (node (node (lf 153933305790484) (lf 918820093944234012) (lf 153933305790484) (lf 153933305790484)) (node (lf 35738356244527) (lf 134700913049622) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 7305676347593705472022) (lf 1843297) (lf 1843297)) (lf 100064618266635)) (node (node (lf 11476983971) (lf 1008905279020417076) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 7231799291609604079624) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 1071965573703647302) (lf 2023635) (lf 2023635)) (lf 94564711235591))) (node (node (node (lf 79174032212100) (lf 9329115236) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 116555346772026) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 828744804203675660) (lf 53331750363153) (lf 53331750363153)) (lf 3293467)) (node (node (lf 5570207763) (lf 6845923352) (lf 5570207763) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 981901275053113428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1835222) (lf 828755799856988180) (lf 1835222) (lf 1835222)) (lf 3342673)) (node (node (lf 1286173) (lf 85769960849436) (lf 1286173) (lf 1286173)) (node (lf 21475369008) (lf 1103496269055787046) (lf 21475369008) (lf 21475369008)) (node (lf 7181475939) (lf 7674737329858134196246) (lf 7181475939) (lf 7181475939)) (lf 105562176487448)) (node (node (lf 12148056197) (lf 8043699249423435006004) (lf 12148056197) (lf 12148056197)) (node (lf 1477224663142154308) (lf 891800696276959240) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2023607) (lf 909828290939273254) (lf 2023607) (lf 2023607)) (lf 98962757812235))))))
set_option maxRecDepth 524288 in
private def p26738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bda772c6430cef1d4c33b469b8506036477282571ef918b600a862d0d353eee0458fae9f7301ac18d81549e9f3d3c1234e5f811a397a7dbc04f1cd93ed60708f209f6701240718e788417018c1054fb188ce172232ac579038d02fe32a80be9f5f03d47d6c46701a53eae79880968cc31cc43304f9d80da3e727d4c0851e913b2e36d86368c9f02fc765864e9f4f0adc0694fa5873e3e12788cf11017d3e8e1448ee49f431b74377c7550ddd3e7e046829501a5107e047841e9f3b13ac0ab4f97858a034a789c0f1038d1b7e05f8f13029d194e05f864f0ca61d4c3a186370dbe3e5c1f14423811e108a7cdc06b052e034a7ccc3fd09013e560d980831f293e5e00380789def0c2c77b4f9582023e4e1858f488caf164432b4f91843e17227c7c035012d195e05f86571f1b1c6439985ba9f17017c1fd83e49e970a247a54eed9dda02fa32cc659017d3e2605f864f0ea618dc03c4f87899e14027c2c5a508213e0e31d86fc9f03193c05f4f7f84a60aba774cee904151b1636280be8e771d5c39d85d49efb024c79bcf370d353dee02f8f7a8d5b18ec356407d80be01f27bdc03900e93c7e02f8ee09def017c78f87190d36082400780051ded3c7e02f863f0cd63c7a788cf1104191b1632a87310d893bee00a80bf1df61892353c7190d4d3c060468f009eeb07647ba4f7980d2139c0ab46d78e861b5a372c6c90dc93cc679880be8ca3194405f4efd868602fc77e816c9ed302347b44f779ed60dfa7bac08d04ce093a7b9c63b0c8d090e1a182429ee3021412146bf8eae1afa352c7310d493dbe37f86c90c993db63538f378e32192a137c08901ce09bc79b4f6b8e921b3a7b4c1df053a09427b3c895115e282c0908928912b225408f812312cd22564768127112918b638c862c9ecb127476d46338c661c22389ce9f0ac51af63ab87128c6b18d435e47498e961d227b1c657017d1c163ab87049ec30b4c1754f5f9d9a0ba27aec48f0b913d6e16982e89eb31ae436a87511cb13d5e164838e9dbf039476f465d8cba1d5431c4f5588d2034a786c0e31e193d4e034831902a93d1e1698f469ea309147a7c0bf1df61a8234fc7530d3d3d360ea8591041d3d2e05f8f111dc91a5e3a186968c771d0c31d4f3d80c63cf27a4c061017e3c4c0a94623817e193c31186a905613d1e1748ec19d820d1a397c7590d7918a634b86290e5e16da7a2c2e91e833b3430246459e8219127a1c6a11e833c641574f3f809639ea79ec03700e93cee1698ecf9d9e181279cc7550c893cde02980aa9e6b1d543504f119e221a5a799c1c1072d3c9e0318f269e63193c3a986429e5f036412f82ae9e1b022402480aa8d27012402581ac8c5f1a4c34d86230c5e18dc3718f0c9e5b194c05f4f0d9e1a01e2795c7430dbd3ca635782ae9e4f07541054f25873e13541f54f2381e615e40e64f21817e193c31186a9055d3c7e03a800302993c7604982ab1e37191478cc7550d553c5e0478f1588c6034a787cf0f017d199e3a186669e27199c788c7430ca53c3e32a8e8b02991abe31786ae9e1b001c1f24edf8112065c76f46638ea6198a770c075017e3b8431b4f0b86ee0ac2784c7310cf93bce77986929e0f06c40a64f058ea61a4a33cc7550cf13c0e13c827d011a0a7c780c1d904a11b6e3a986da9dff02fc77ec6791df71d543284eed9dda195a0bcc08b02f13be608381548cd319a439886989def053403a8ef58cc63bce3a986369de31d5432e407f809201fa777c2c9072d3b9e0468ee69d0f023c7434eed84123bae317869a9dd31a6c05f862f0cad3b9e14f824c82fb022c0be4ee583aa08220bec10f02f93b8e15580bf0d523b863a9864e9dbf01440554edd811605f2760cec10d79078e0f081e30bd13a9e1a885351d4d3b6e25f8ed98e12181c319c6330e9d3b5e050844a9dab17c43014ed382d60612768c70905a618cc35b82ea9d6b3ad435e4ecf85d63b363a386b38eae1aca762c5ed1d893b2e31186f909053b2624d84be9d8f0d5430844d78bee0f7c26b4ec585b60bea761c11b05d51b2e2e982ea8d771c1c25f46358c6a1b2c1bd46b58eb21aea318c6b506f618c43674ec18eb21ac275fc2d105d53af629386108623052c188473d8e7a175275dc4930b913ae634387078e961c1a339c6330ce53ade38187118eb21c4275ac7590e893ace381870d8eb21c32758cea90bd13abe3438ead8e961ad2755c2cd0572034a754c02d005e161a753c1bd014206aa752c5fb02961362124c29f04913a8e14e824a9d43158474fc7490e961c8274ec49b097913be27884ef02313a6e29681c69d33023c23583ad08453a5e08381389d2b0abc749c6930ea61aa2361c7530d853a461a786109d1f031c0e34e8d8dc23a2e39886689d13076c0ee85e887db01b423583ec9d0f11b4211407f80ce03cc03f4e8581d60712741c47501a53a0629684469cff119c2ae4e7d81d6071a73dc0eb1cf3019c03f4e77820e04ea73ac52d089539ce06181ca8aef15dc3084e6b811e0e9c7354e7188ca39be03683a507dd39b603380ef00fd39ae2188463083539a623283ec9ccf14d4732c3570c21398e2ec83511cc314d43084e5f85420932393c7570e4d397629686109cb717cc3034177822e05da72cc5f50c0d395e25684af0065395630385cd05d1394e16c835d068939460ef829d0429) (q (ReplayFast.packedGroup 6 0x429e271847107e542562359094a14b0b6c1aa82faa1470a7c1ba50a189ee0f3a84fcead0d9d42761c8819b0c21426e15d8396a13314ac30850978962146a0a0c10902e904f60a0801b027942561d683ee87ab02a413e43cd879a007c1ea509381d202ba848c437074e0f3a847c4ab09a1423630084f4a1170d34308508985b60bf2843c6c11d5a3d82842c1c107211aee35d8714a1074204175413382661342840c5cd0c0d41fe2558518a0fb177c28c4f97856a3e5a83dc5bf0b7a034c8379079892a15ea83bc5bf01a541d62f990738c0e41c67b5837aa0df06fc069506d826a0bfa440c72f0d0521de43b85a7110141ae169834aa0d30764125506785760e3a832c0830102061a831c7490c0d4186233849501a5417e24e8510a0bb018c3718f2b1dd63cb4005820aa0b7021c22d8724a0b3022407280d2a0af183c22150558a4e147a380c5970e561c02829c0550159414620f8423074e39d2803c0f3200d32a679c86dc988f037c06b80dd19512f961f28ecb00f12f766238bdd03762f92623c1b70372311a7d6c0f31f591cde03084d50e6e3a340a9504f8cc6190a826c0d90856010404b504b8a5e06ba024c0490159412608781548aab15542588518a08f043c0ba5045822a05d2821c1b706160532820c4b10a46152c28c503f874a13c47fa503d81b601042168096a07705d40bc81170a313ca606c8f290cd540e60cd81990c213bb60418063051e06cc7765037870e073281ac5750c2140ce2c385e8a063067c0ce8610a05f14cc308502d8bfe1862815c3b1075e17a2814c6e507c53bf6042828b1df93d3e042828b06863d3a813c52d0885409621f819f0159408e18580fb1f4619a40a6438b87161842810c46507dd407e09f8533035540762a9901b8b7a186280cc1d11ef63bce7798208a02f0b6c17c50158bfa154430e5013806a0ff4216807720233dcc04a438387060dd2314c6291e4d403e03480d2a01b109404a500b851a3cb2804c0d1092d401e2b881caa00b14c430850038af21402800c343036605b27ffc35704f53ebe14c8fae9ffb0e6c1f14f1980d23c627fdcf8507a53fe619483210bd13a0e1538e829fef11c427883f29feb11c41fa4fe19fc204a27f9c2d306893fc621680949fdf053c74580149fdb067c3084feb81ca07127f4c465092d09ce13986109fcf03a40d1843f01593f961d283ce9fc700c41e84fe18cc6196a7efc4d502a53f7601682009f9b3f341ba4fdb89ce056a7ecc12b0cc200527ebc3a507e93f561818f488cfb05b433e82469fa718ec03c4fd18c561ac27e7c3750bfa3f3615386189f9717f430c4fc980a603941398fc7833a02aa7e2cfa30cd23c1a7e1c2a706e93c961408f248e1f1c3c2ea4fc186ee0dd27d5c63b00f93e9631d80749f330e941e94f959e5218fa77acef500e93e3e369837a9f1714b40e54f8587560ea42f44f8188aa120a7a6c375054e3d0e2fe85510c313c967a182449e3b0a0c3acc0d9007e097c3ac4f1181e6125a774c4eb07e53a6e300832e866b1a5c104432d865a178419a4541837615023acc0811e391a6e040869a8eaf02047d5475580c63ba23a9c0631e211d2e0258e788c5f01943174243810a090a3a1c0df1f311d060438f848e7f021c7d2473d851e3e5239cc0651e991cde22c8f248e6b14d474d473388a23e2a398c0811f1d01e602f807880eb017c03a407b80be01ea03bc05f00ed05b6041816c8413018c10440978102025a04cc08101310916042824482df020c0b74171810605c21f3c06507cd0f9603283e481270204049440d810e10321f1c06507c50fae03283ea87d301941f4420f80c6083a106c0630419054e0308152829f01840a7415180c205420a6c0610299102e043840a881f021c207409581020252123c085048d104604384108e5b1d2c39e47298e961ca2373c74b0dcd19c63a586708d0b1d5c34246278e86189a348c7430d21197e3a1865e8e4b1d4c7c046218ea61882376c7530e591b563a986ec8da71b5436946b98daa1ae2345c6d50d1519d636a86748e471c94391470f8e4a1c3a384c7250e111bae39286ea8d131c94344472b8e6e1caa374c7370dd118ae3ac862a8d931b2439a471b8d921c6a37fc6c90dfd1b6636486d88e331c6439944a78e62129a38bc7310e2d18963aa86248d1f1d5434745d58e821752380c73f0ba918ae39c85d4894f1c0425340158c560052313c6270029189631280148c43188400a4367868606cc14583669f7f0a7c1284fa380c63e8a783c10100c23c1a751c08d1d45092604682489cd301b4734441b811e106a057c089015d0bf62f682fc85ff17b417f441d811e1072210c08f08410856035821484a30234128424b811a092a126c08d0499093e046824e87df01b41f7415b80d2056a056c089015902ae04480aa81630224058415980d205620abc06902ad13462f584d085f717b417d43018bda0c0217cc5ed05f105de045817682eb022c0ba417b811605ea1f8c06d07e10fce03683f287db0eb41f64f3d809e39ea728c06b1ca13c661538f549df301a477c4e7f81ba3cf20d3c89513c905560348154834b069c30781a48d433c6435046c58ae239fa2a0c54102a619ac1b5c6c706d515062a086c506d53ef62b781c69efb15e40e446a58ade07221fac06d07e919f6352867c8d8f1c6436346f78d92) (ReplayFast.packedGroup 6 0x48408f87f68fdf01a40ab802701a51fb625487d98c0217a22e5c5cb0b9a44223ebc52f0af51f4e2ff836f0c391f3e2588519212a13d23e6c357015209e23e4ce3718820fe471f47c7982e37ec1fc8dfc8efb37cc6ff85a51c091dc63b8877d0f991dc63b887ed0b56221a3e0c25f193d1ee6047808b0a5214723d9c2890e491ebe29688668bab175438484bc8f5b16bc438478f8b621fe23b8c7710b5616bc43c477189b21f243b887d305b217d43c747a98a46216a3c7c08f011a181c3a387af0f9e1e3c39d87e90b3e168470d478f811e022c24c849d20aa1f623b8c7c909b243cc3c787b90fb2022c3b887ad0f5205ac69a814b0fae13dc060808b038e362a3d6c08901160d440d6811b026a39643e387a58e8e1acc7b0478f8a621de63d787ce89b31e9426c87ad21fa1f2419f87b30ef214cc3c747798f8e1dc416c87d302461de23d9c33f0f8e1dc416c85f50f661f4c0918ece8f6717ac3c783510c211e3e19f87c70ee20b643c787a88f5f16a43f447ad89b243f43e6476d85a2047c17544d98f4a13643b6880e8f3b0d44044808b10191df62d5882e8edb0cfc3be87f105a21db43d9878f823e1de67ac82ea8edb1fc4168877d0112022c1a88e590e8e1acc175811b024606b4299882889b31e9487984d921ee0cfc1a88d93071a0e143bc8089011a1db43c782230f3a097c63d830b192d1e766ad830b1be11e3e044808d1c2a097c650476d867e16ac3b64779811208fc3c78343190e1de23c7c23f10d21de6410876d90123d647ad44d9867e43cc0608027003204e426c838d070a0e240e391030eda1de465387750f0f17ac84c4779804e006409c808902d60d0c3c78c6904ae341a3b6c0c1038e0e241c2838d004e006409c808d01161db43f78779023e2d5c663816b1026148c308476d804e006409c8089011a022c3b6816b19161e3c631825f0f0d1e3e3ba87b90f1e047c3fd47878f0e3404672830b043233b23b6cc891a6636646cd830b04be365410c8d9089b30cfc3d290f309b21ebc3b6823f0f811db63d6876d1eb23d823b6c76d018200640468d3d02ba39e45fb44d9804e006419f81390112022c41b8c85067e32740138019027220dc11f8823011e022c87a851f0a3a1ee443184990a72215c41084d90f39208e0138019027220dc11f8822993b009c00c8139106e08fc64e8027003204e441b808901163216642825704b636241138d82994f02240458c5b04ae096c66482271989327641185270b622142646c523038d322e044808d193a060467e4c8784b60954653486d8e8e1acc7ad48698112022c12d82551915219e0478089091e111a42dc08f0116153c28e4837811a361c41b818119a520de044808d1919208e43487c0901b14bc0e081aa8ff316ac42847c3893a12fa3dcc08f0116149488547878f8632dc1c28cbe8eeb1ee43fc8775024e1e1a3fcc121023e1fe23dcc76d0f5a048c3dc47c399760d0c65a43118bf60c423d2c8371046321c40687c302d621b43d2852510b6441c16c812705d61adc3848ec921fe219a3d2c837190e20343e1816b10da208c047808b21ea147428f88670a721264255885b0f4a13662fd814b0242136475984be901b208c16c83510112009c00c808b067e1e944069111035a04fc889c5eb0c214446299852910b621b4887c49d0246442625f910585d6407e35c870a9b27022401380190116364a643c089004e006404591050f860d4419f910f22121fb4643838d1b27407c0d24c87811202340458c87110e08fc644825f1b31321e044808d0116321c6c882571b25443e19f880d10460b640f482271eb61ac4397834b221e1fb411f8886a21f0d44886c089011a09e2885c4ab0a3d44261a88089011a09ea882d105221205fc044802700320234045833f0f4a04e4406811f18b6331412d8cc6a21305fc0448027003202340458227067e1e9409c880d023e316c6648257198d44163f68089011a44143f6834f011202341138278a20f0cfc4065105857609da87dc35321f543f61a790fc9b0f02340458d86a20716ac3e051018c1e43f6044808d21f921a60b58868a1ff023c04585218962155c29050fd857609e287dc1fb04f5422e2f6908aa1f3075431050f78b56208287ac08f011612c428f50f3804e055284dc34f213543c63078396a1df17f430e42658d66099417750ed83ca079c2f450eb810a0a047b15093a1260d5c0564fa188ae0e7c1f58fa1082143a603181d10c41439e22d839f0b220faa872c1010dbd438e20e84230a4e425a870c08708b21c9286fc28f03763cb286ec0d9174d436e0e881f0a1b3039c13480aea1af03c406950d59a2e0ff468850d388e60fca868cdc71c4238b4867c299070e0dd2866c38d070a38921f0c101036201843288f2d1e92189434b83e1041d39561bd86cd0d9e1acc3a48e54a197013473c50c99e9a0732863d0711cb143162be858114b5430e2398618a18303cc0728c70a17f0a0c1438cfaa17b0ec41f750bb806a10a404a4f6d84ae3db27b8c64301253db60498f6d1ee142e60d8810102d942de14c8374a16b01dc806cf8309053e967d28646a00f035c01a90070ae2125c0bf900ca167023414f80d2a163037403a50af8c4a18e236fc0610dbd42b602d8032a1570b041a780a304f11a8614082ab0d423dc2322c25f0c8a025a854c10f02b1))) (q (q (ReplayFast.packedGroup 6 0x17ac7c3806b00d2008400b8cb30b82171c30887bf05ea375c6d88dbd1a8604e422f829103a203740d087a7032a32441818d8d01020f82659c0c300d6374c7058cd3038e0e340cb8e2706ee05fc78e8cb299e7140426685eb00da33cc3df8dda99e7140426685eb09fe134c036806b00d2008400b85c10b8e18443df82f51bbe35146d98dbf02720a440d087a7032a324c1818d8f04be3ca44314ced8ac2345467683f9045e33be28084cd0bd601b43df8daa99db158428084cd0bd63e1c67687bf1b5133b61178d1499d71bbc34a4ce9851e3bda671cd0710f710ec30847bf9a0e1842373c6b305dd158668a8e470f7e338c87f887b0ac21c84373858b07fd338e0368ce88f7f345472383f910ce1f9c691850109961efc66ec22f19d51efe66e8e9121fe0cfc3df4cdd99be334e06181cc997308cc6864867804a005c2f583d316b51f9e06780c3092e17043f3806b19e634942c8829108be10940668023197234841cf88670b4a09446814cb980d633cc2e38d0901ba34941488425019a008c21984350c2231ac65c824b1a06095c7938f370e611f9e21285c7086210f421d86110fce32e46838cd29973030c1298357069e072c66a80dd05060abc3558f390e6231723f3c0c300d601a402e802119de32e467b8c6101ba42fc22b80350fce094c1ab834f0eae05d40e581b11b091f9e0358cfb19ee0334011824b19da095c2d287e699a7338c66e85910522117c0668023073e219c2d2824b19a5345672380cf019a030c036806b0046442468b8d1319e2125c1fc84251a2210c42e08d151a36115c1cf82910b22219c2d2825119fd44267239109221701b428084cf0bd6332487b5109996a0fe42809107899e3712881c7a121ff3a8430450f79c7643d61fc8e34993f327c00683eaa1e706840554e4780da019c12c8e471872364c8798f871a2543ce12c806700da391c61c80691ad605743cb4ce9845e33a27e9c1751b1e06046494f59804a005c1e84e47989e0ff412c806d1eb2391c7c38dd09c8f030c0e38d070336444c2804da59c8e1cf46d24f5984b2313c3cb8f6d1eb214027b6c06d00d235140ae8cda9eb317ac06181c71a0e40ba3cdc52711051e5e3cd87969d7b145c4414c4f80da0964033806b183601a45f0847b08fe030c27f84d317fe071c0e68385188a06dc185828f0e7a2fb40c7818d176a2f2404080fb1e91310e1c281cc8caf074464e425987ee0fec23d847f019e019c0108259189a3d642ae84d31d7a019c0348bdf00d6306402e808303621cf46218617189e0a4432b4f5980ce31342ab84fe9df70e7c2054ebd9dba2faa5fbc1b121c9220e0108edc90670d7c1a247cb804a005c1e94259804a005c12c83d28f4f0bd41a8834084b3132c75e83fb0bd611ec23f80cd00ce008c30887a706ae092c119822f04b21f14130825d18411f163f085a70fcd1efe3f5880b03da21ea12cc0671816019c0118357019a092c60482590e8e182441987eb047e220a12cc06700460d5c066824b18120d5435982590f8a3d6c3e547bb8d660ba23d3c4cf09961e9c2f5861117ee1eec2d387be97ef030c0e584cf00d601a4033805d00423bec12981751eb23b94138826d17ea2f4c5fb8be717f2021414481b11e413d660338bbc8f4b1e943044efb8186019c0108017015605d477d47a78bd6184406180670042005c1c4834f06a202ac0ba87a71df72ef4772cba703022f9a3d3c7a70b5e1eea75ec3f707f617ac23d847d08fe030c035806900ce01740108017182e2f6c61b84cf09962f147598ebd0b8618441a78351015605d45d88be9007a060404a81b11e613b2606181cd1b113af603380c3039a2fea759c0670102021c3b18bb1086e30ea71bc75b0dbd386e033806917b606c45f48bfb032239ca2e1c291050631042e18c2a9c2b364c61c4be5802600145f24df187fa35da6cdc067186d36661fe815d1ad136560368d9507f60ff468f4d9580da019c5e483f7178d05160a381451df5364e1fd83fd1c61364665480949b1301a46c1806717f5361e010801702760d5409f4d8399ae05746a04803841e19a40a947bd90061edc3de4d3d819e030c75e84969a6705746b74d07818634060e68351038d332606181cd038e0d4406784970e6a1842663c0671809331661f8d7102ba346265fc6b305d51e6e2d3879a8cbb04ac32e80748f6f0d54730477b8ee63d6c3bd47ab8f561eda65dc5290c2132d60368dc68f031e643c083df0f111c3e2fb870f09ad329e035806906de0cb2650c1231d91327e141905c993b0a0c3aa462f8c5e082a474c0db036a06042838ff11dca23a264bc1d119170a441054c898902321e7e986fc990b11cc1f74b57886e0e9c20d49638ade072a474c0fd030205ba351c5ff0c35091631386a3048921c614380d91e59145628a8edc90cf10342db87190de905b61a1825710e205b4001800f10cd21c633f8f090d4e19241218005012521a6283817090cf0a047b64863836204040a9485b80c206e47b14857896620de1da85e890530a241074823836e054a2aac527082a1552314c5910b4a18a2409d0710c11203e0e184910af520361ab81ab20961fee0848edc8ff311bc1da841c8fef41bc3eb47f18fe21fdc448812312c51fde08f812711d11fc645589250242281a3dbc7690f0a049c3b947ab8fe21eac09187b68fe3) (ReplayFast.packedGroup 6 0x217e184810507f20fec008867509aa14e43c4885f091e0bdc691485f8fce1e242b3cc2900da01a428084c7099a13d42b386110c020bd41a047e790ce1f9c691467580d235e4034806b1aaa17046bd85910f31004633a8781020a0fe41fd867509fe01a40088d790af2350a008c0730cea217c27f83fb07f20c2422e810500d606e426a876510ca08bc11980111c161efe6f68e2703a21efa008c06b00ba17042bc8db10022375a42fc3fb07f2041406780c300da43dc24b88538af2371233ac3fb07f2041433a88671a461f9c2bc8cd88ceb0fec1fc81050cea38d417b8cb310a50bde1fd83f9020a01ac7058e3509a6008400b84f7027604fc17b8ded03a2374c18483fb07f204140348d79037238d40358e0b08ba06340cb82331b4e311c71380830f7f21bc1ed8c9c8ceb30a406780c3092e15cc27b8b5c820b009400b83d1004a005c3fe8104874701a403381b917a504161d1867500ce04142478bcc820b34741848105074619d442f84d50372117403582330f7e21c421e843719f234346968087073e21ba438cc710af231723dfc42510be06e411987bf0af208bc66a80d7006a01ac02e8cd10fb6333a3dfc7bf1a19217e0348cc30af232da33ac3a300ce041418783b9061201a433a84d517721f9c661467587460c24082845d1a3a0c3c1dc806b00d219d43f38cc319f206e442f8c71086e34b41cf82331a1a021c437c28301ba01740018f2d00e23cac08183eb001e08147a4485f861e0ee43f3842519721efe06b803500d633e402e87db19b919d6033845d00d22f345dc8675086210f40dc8bcb1742019c0358bc100ba17042e38bd11786439c79588708ceb02040438ba1086e2f2a1d1c10507f6019c184806917721354012801707a6132c033830f177a1efc27b878910ca058c33a87510c11041668e830f061201b4082886f1a520e8c2af885e90d7132c30843a380da019c5e48d0b00d233040dc845301be01740128017074621ac32c86ff07a2109424243a380da336c281806d00ce2f246858069198206e422980df061e14e4061805d199a196438d854309a613f427f852b098a146c1d18e5d1a4f0e240c881c49a4b07441044ccd818601b400b8081010e020c6368d27199a063c21b80ac9a1701ac0368cf5050608cc685486b819e01b4040808718da2d5c6934105820a21ac437c4cf10dd21ae036857919b50416184853900da033c06184971f0e10c469387cb0876131428c8477077234944358609020a0ffa692c06d0a0e220c6664d1d804a005c1e98d1d061e133c66b8d218af2332268ec06d00ce1f2c2678d13978a344c1fd8d168c6718cc25e400381ba0a0c39286df0c6e000c03a4d1597360ff45ca4d098042005c1a983570271340e0ea875499f70a247934c9b81ba01b40358de5193600e412f8fa50e610666010801705ea066409c4cf78a5a0f3a677c17517d91f6e14181d104be1f6a670c0c3002e43ca3edc757012e0f743238697041515ae06680670046094c125856b175209545d646eb8bea3d0475f456b84ae097c604430f804a005c2f583d286130c3c03387db061215b42bc8c0486131f6c1848067004a005c670856b18ae0fdc3758c4c8ad70c2418787db19c215bc2b583f7004a005c375806717f930a601080170bda17ac09f456b861e15ac18487db019a01ac033805d0042005c0118b4b183a30f467784cf1896184417a813902fe0d5c3d381a104960c0c5db8c29008208cc34d8c3099df019c5a5856b16b933863ed806700da0c3c629856f17fd337e1198c2e8fb70c3c03687db07fa0fe466f806d0ada15e46ee4cdf9c9e15bc6ed47db86121f6c1874cb59b960fec6e34bcf9ba20fec6e946eb899e1baa2b0c5611c992d766c3861090df009400b86eb8dd60f3a3edc025002e1f6c3fec4cf07a51f6e03687db07f6392c2b78dd08fb71f6c726856f1ba51f6e2b685618af23752187c3090ac221d418788730be2180c3a3872716ba0fec1fc87db0a02442c88347db8a0217ac2668021002e184417a886f0ffa04e42be87db0b192d762b0887510e617c4301874f0ce6058c3c94853845e37b2187c50110a60c2426685eb061e15844378b5d00da364c8858cb496bb008400b822f0c220bd467787fd02721f6e0f683570fb5214e18484cd0bd601b403387bf17fd0c3e28084cf0613214c184806d061e34a46ca8b5d10bf140426587bf19b5214e184806d1a5615bc66d43a39eb23652187c06d061234ac2b6830e874310f48498610861f15841848477019e030c24b886f10e621d42f886030e9a1d14374870d07fe0ee41e188530a62134424c84a909ae217a184c30907f2158418783a110ce1f9a1d0c3fb018601ac0348cc31a2e33e466f81cd070a0cf468e830b10290c3e18483fb061e15b42b78cde861f34bc2bc8ce08613019c5e7856100ce0c24033806b17821e4c43a88730b26180c3a7867302c50c262b78bbc802316441488f2d1e560fac00883a307423d24187830919e7180c31587448ac3157c2b045678042005c308908b06a204e22b0c5611c8e159c390867102c61d24676c6090f41324603580671f0e3062375c021002e04fc09d858f8bda1eda082c6eb0e9d040e141805d0ca23d8c64e86251dd6164c2c78103020a082431581450e8a180c3d045619c8e34542b08ced19e60fe401c8501099a)) (q (ReplayFast.packedGroup 6 0x17d4301874d0ea21cac3698bbb177e07d41bd82b083eb3c1414181d104161d6c036806900ba0c2c1b185950b0615f487481f303ea03f412f811d1a6e32040c7876886c70ac422a83630e492efe03680691a9e37ac07d9042977703343bbc38506e91dce03680690eee4064104833d0676353c007877f0ee6410c72a43ff820a0eec0368bb9061e34843d083b9046601ac7078e2907fe0a0c06e86e90e9a08bc3018def0bea40625dcc3bb0022046c0618bb90a02071c314c4ff0a6618a25dcc10500da00441dd8bb91776057468a80c30aea18441c481c5176a0d5c73a876f0b621e0a5ddc06d00d237c46bf4bb9977a2ee41c48bba977b17ac8014bbb819e030c3088577092e14c42804bb98af2334a5dbc0c30a6a3e2a5dac0c3206207121ddc06d1b8e0eec1198dbe8ec706dc67443bb802201b46e3810500420eec0bf8fd3002204140368dc7077605fc08d8f6d00d636cc73f863f0d5e0a0c06e80c3002e3dfc05543bb80da01a46a280fb02363db40358db31cfe18dc31c8ef11e72037401b812b09762ed46ed8bb71ba20efc1dd8095192608bc6d590e9010e1d8c21a8dd8976f01b40128017079e109421e809519252ed60368025002e11dc1fe83d3179d2ece25d812a96bb132c1e7479b8f3618421c6c43f0c2104160368067002230e4082838d17fd23a624790928f67030c00b826b01551d9604281d50c490e36036806700d22f8407d876519a60ddc033806d00d22f841c28c45036e01ac60d838d185e0a0c18581530cd61b1c1b4476580ce01b42af85790ade314462987b30eca337c033806d00d22f840dc845300d6306c02e828301c219642a3c71b0a8d1ece03680670af201a45f0856f18a606e4628845301f623a40e0852f00d6306c0618b5d17da020c3d98233185e038439e8f49188a0c0c86447b380ce01b4628806b18362d1c061828f188a432418187b296bb019c0368b471667064430848e980d601b40338c1b00d22f8406180211f7a07140e38c53071a0e142bc8c2f188a314407084530e7a33ba439c03d030204aa438c021032205d20a2c025002e14ac67b410580ce01b40828c51008e01a45f08c39168e05140a5814917fe15d42b78c5308a61ece308806b00da019c60d80cd018601740118389038a06741ab8bb50496020406d8f4b1849159e3d98642828b011c0a2857500d601b40338c1b00d22f8461c8b47019a030c0118611071207141aa835703220d041258bed06063f146124309808a23a20a2c06700da2ffa082c06700da011c2bc8bfe808f134c27f40118612041402381450022033c06184970a72159c437c50110cf13fc42fc5310c5312a42684011819e011c0618145092e0044082830900da01ac034806700ba005c5a08bc51872305c5ed8c3708ba06e426a839b0b82171c2e187c9185616441f586e510a62ec47f384350c2230ec670862904da308a0a2c011020a01b40338145187230dc1fb8c3c828b041400881450fc11f9e2c888728fc301b4033869b97fa300c1fb8bfe828b0c2429c80690022019c082869b008e030c0e6838517ba071c0cb817f071a0ddc035822f028a117417b83a3033232443e8c3f718390e8e5db83f717650bde61683f718610666040805d050603642b58ee2828b01b40358067183630bc5da8f1d181d011e0088105061201b403382f70fce05143e8804717fe06645e440478fa205140338047178e06645fe404780ce217c2bc804704662fe2023c06700d2217c2bc8bd309aa2ef41d1845d0fa205141418611045e1f842b590dd008d217e1fb87d1028a019c34d81991805214e040828301b219623f3c011020a01b40338c39186e2fec1fb857918791f866848ce08fa3008400b85730a5614bc09d869a8f4f01a40338bdf07ee2f8a34dc0671b2a2f320a2c0670042005c2f685eb027e2cca023c06700ba00841cd869b06ae0d4c3d38175177e2e845dd81d1008e02041f0814521c91a6e3ea84f70fa20f0c3f042f780220414184806d00d601a40338c1b182e2f5c5e08c1909aa0fdc60e857305ee361c684822f09ee338411987d50ad6305217bc06700d62cec3084011861214e4036806b00220bdc1fe869b1bfa33d470785670af236ca34dc2f7007600443f388530ae615e434d47a78042005c09c469b819a01b402e8021002e008c66d8dc716de184417a8d0902723384119817f0f4e324c6df824b06061a6c6dc48538fce004408283090a72214c036885f0ace336a42fc0cf0186125c0e681c70a02159c731853509a1214e008806d171633246e347e785ee0ff4008810500da38ec6948d150fce01b46ed8199833218423f3c021002e133409d852f0a011efe31b80748ceb097c04b42f780220414184806d1c62347c5ca82f70cea37440cc90348ceb01b4724845301be13fc2698bcf00da01ac70480691aee030c0e681c7070a06346d242f780da04140088e311a3e0c2429c8567020a004403685791ba10046082806d07f20fec3f3801110a643da008c7e70cea01cc1fd83f906121174082806b00d200446bc8e0b1a4606e426a82f70eca08bc11987be80231f9c24780108fcf0fec1fc8105061214e442f87e70acf159c27f485f80da43dc5c48cc91b8919d61fd83f906121174082806d00d6019c02e86750372135442f90f71bf617042e387c91c3e164406e8c9f0005) (ReplayFast.packedGroup 6 0x1a45ed806b182e0c2c1388c3487770e8405c8067020a099c61e801100d22f6c07d806b182e410c61a81f5187e15bc12c82718c2e1f9c620426b808608ac6064267817209ac133866b0e320414033806b182e01b42e085c30f92117c2c885ba84cf033c06183a10af2125c082806700da09ac05c83a10af217043e4845f0186171c615806b182e170c0348bdb002203ec8218c35186e01145a0805d084a09c45d8808104ce036421986110702386c0e5872502fe190c04a4271887e09c21d0c06701722fea138c5790c2206741c08e7284cf041403380b91876115c0438425002209ac61b8045073601a45ed80fb00d6305c5a0805d0122099c224860f0b86171c3cd8c2b17d203640d8865084d70044033806901722f6c07d8b41020a05345d8803d04d61094218843b18760e7c5fd82670cca09c40d88be910e21842133c08100d6019c60b80cd00ba008c79c86250eca07446118c0d0496094c133809701b230aa138c0b900ce00440348bdb168209ac082843117f609c407d814f09a6135461f86c509f212ac82a88711a7909c603380b90af22fea135c0cf0186009400b8497079e13dc033806901722f6c082878909aa15b461f414d819e030c00b843d092e424c0a28610817302e406e80d7020a0fec1fc814d1c46387c65283a11b7505362e380b901ae04141fd80c300da005c87b8b8d196232d4096861104e23f1a096c025002e11045ae40b9802200dc03a8639029a02e40968011020a0fec0348d6f01f63bc479c8037004a008400b83bb079e0ffc25d8cb1025621cc0bf826a877700842128437196202540bf818104d705d46d0412d802204141fd80691ade03ec0358e010c723bc431b803700ba009400b8e41010e0e7c87487651bd238743e584bb09960f44095817f0f66111a05cc14d04d618e479c86370dda004401b8105019e0334061806b00d2008c1d080b91aa631fc2bc84970b82109421885c71ae6025c6b68d6108be164414385b70b4a094c1258d5c81730c3c31c8ef10c6e198c0088037020a033c06180fb0af2125c218843b0b8e1844096814f02a202e405e81b1077621c46cf43bb884a18dc36a86db0c7201ac02e839f08160fac3128503040a220c6cb412d802203ec01b806b00ce005c01184d309f212ec095812d02fe0b9c739834f040208e2135c26b020a0fec6e5426b80d204141fd83bb0f263504135853922050eee034856d1a8209ae00886370cc6041407d8dcd03eb06e426a814e829b04141fc806b1bf60fec71a863f0d5e18dc78280cd00da019c01185c10b8e1f2470f8591050e0abc79382530496385a082c011019e030c036806b00d2041401b83bb03ea2e2c6fe8d6b02ba05346c98e3b0af2125c2e084250b8e38fc710828701ba39fc31c863f1e721abc158837703962edc0bf8611012a0674656414d802201a403681f51ad604140ae83bb006e11e471d80df0f7e07d4082801100d201b46b5815d01f600dc1dd84791c76037c32e856f1c7a06e4229875f06b6198c0a6830321a201b40358dfd00ce017401182a9050609aa32ec10503ea01b40088037077601a46b5815d08f238ec06f80fb00d637f4033805d00461dcc71e81b908a61d7c32e8e21050639fc31b826b8e4a02140408e19195a08e413582488cbb07d4082801100d201b46b5815d01f600dc1dd84791c76037c3b98e3d0372114c3af80c3070e072c0bf87cb097619723afc06900da35ac0358dfd00ba0cb4716828f06161d7c787477383ea01b40828011006e0eec0348d6b02ba11e471d806b1bfa14e472388750ee61e0c1ad830b065a20523c1c06d1c4238b41c3883d06fa3dac3044773820a0044034806d03ea35ac0ae8037077611e471d85391c8e21d406f80fb00d637f403382a9050639fc31b86390c7e08e43318ef10d5e07a43e59043097604b472a82b088f301a40368d6b019e030c02e85790742125c2e08cad0862171c71f808101ae38e403a8e21050e116c31b86390c7e1c9479c86af03720ac471e8377200d0ffe0618025002e02b41e7817f17650e8618780c3002e40941d041f597720c3c0088105077608cc01b806d00d2348411781f502ba01cc6bf8d631a9e0ffc6ba87731902160c23c818f01fa34da3b9c06900da01ac0ae8d57006e030c02e808104be1d640bf811f1f7a436c6c0869108a6437a3acc25f03a20a0c3ac836306ee191c348869721b608241738303068111e6034806d00d6355c141830f1a4235fc061805d002e160c0c784791a6e19fc784808303661abc05f844f055e35f41298437015d160e0618017038a071c05585751d2111e6034806d00d6355c14180cf019a0174011817f031e34dc04181b3200205bc6af850316ae092c6be8253089e3b8c1bb8bb487ff01a4036806b1aae08bc6a781d105060c3c061838517760714181817f04121a5479c8363176a32021b1c25f012507d60828011077608cc0368bb9006e01a41ff80df00ea18dc331836303ea358c07d9043219a38946698bbb0ade0c0c71581b902990d8e036822f046600dc03580691aae37dc07d806900da01ac6ab80df0eb6017403a86370cc60d8c7038285036e1c9423c844f0f06326c21b8e0c86c701a4036806b1aae0e145dd8cd3060615bc0a681b91c2107d606f87a1006e0a0c73f86370c7218fc3318f050d1e1abc11787730606)))) (q (q (ReplayFast.packedGroup 6 0x40e035805d1baa36c40dc845d09aa08cc0018dbc819b02ec00880b9020a030c0338017019a04b42bc8573166e08cc5fc861111d2019c2bc8102825b004408d8105017202ec066812d00da01a43f0856f034a099e2ec85d709e9069603381050176004405c80cd0fc215bc1338575023603ec09684d30349099e62683f718ad069622e81b9034a030c033861104660e2417b81c5176a0a0c1aa83a30682020406c8fd4825b019c27e85eb0a561344255812d0fc215bc13583f7189a1354133885d07ee033c0618067004a005c426841b189210a428383a317d60df60c780ac84d715bc0678067004a008462b8c4b09aa2174133884d08363154283842b17de0e8c0c7817a84cf184473a8389176904b60678067004a15e42b68c05046613545fc885d11062f9c2838c01083610d4081c267174d033627f811b019e030c28084a909a214cc29881c7092e1f8205dc30f017603341be8103077200440ae84030dd21d34035830f1a42019c60e81050ade315c26a812d09ee218443285930c0504b60a28103077200440ae84030dd21d3403580b9061e34840338c1d020a030c0128017079e04b430885930712180c0e2885906aa048c40540cd81720c3c05d8d210206033406180230f421e642f886030e8e1d3c3a886b30e461b4c13881450c220e240e28bb50efe0d5c1aa876f04961dec1bf825504be328a05dc0b902060ee40828011004a005c13587a10f021e6426985f10c061d1c3a6874f0e0a1ba4391840304e20ffc85080bb0f0a10c4820878d0777127425e42718ad21e4a135c0cf018601ac033805d02ba2fd4601814d04662e9c5fc803d21ba099c24b842504e1099e033806b17ea01742af856d198e06e422e84d50a8e214a096c855024604843de4103820a0fec05c8067025a099c1dd8ba704662fe47ac8425086e3004043839f04d604141fd806700d62fd407080b908a2004407d804303a243a408186f90372313c24243bb861e0df60618025002e071c683837d074321ac1e7437d861e3982133c12d020a0fec05c8011028a099c187822f08a2030c03580670c2208cc1c481c5176a0d5c1aa819117562ea45d783410ad62e9402181d101c20a0c181875d07c1099e012801707a20fec0338267008609aa133c06707f62e9c21b8c01073e1094187814508a203ec043806704662fe4070855f090a184437d822f04cd04b63e5812d0996009400b83d1012211dc223412d8022041405c87cb0996036c01e83fb061e01ac033812d1eb210943088d0717ea08cc1178bf917e60cd6141864484e30cd4135412d8022041405c87cb098a132c06d803d07f60c3c07d80c300d6019c02e812d045e15bc1be84251cba09c41c4823309aa07146198c1f18220d5c12f83350edd0df601280cf061e030c20d851b1a4e1842096c011020a02e4012801707a20fec033806b17ea1f2c26580db007a024423b805d084a15ec1198bf9045e2fcc19a8ebd02590cd60e882830cea1f6c3238147066909c621280c300ce15bc72e8389038a05fc0c887b7012a0d0432383030cce218c0a981b917e109b62b685030ab909ae1178bf284cf01ac033805d0c4a099c13581d503a6301a135c06b00ce304c0e88c0884cf0334011826d0495096618190a2834b01ac03387d118310536187814c81770fe41fd803701f601b4035805d179e36d40d28c950102035c1178dad03a202ec7bd83d9215d06960d2822f1b5906960358db5006e01740e88f59086e08cc6f08dc1010e0e7c8578e7e8177074404080d71ef618dc3318f0521d2053c1ed80bb04150666304849d0c6504b608d80671dca06943b440b98022046c05c8d8900ce0414034812d17b62d841fc83fb1ad2099c699412d8022046c05c8d89020a019c0ae8199025a134c26a8c3f0ade13fa0ccc0671682004408d80b91b1204146cd83f71a4230f2096c25900ce02e4008815d1682046c6c481050186099c61e8451025a30340cc8ec9038a05142b78c3f037209ac2128eb30c2205fc0358067182e033402e8023033a0d5c5d8824b01b602542b38c2284d715bc0a280671682033c0668025002e008c1e790a1098a2134308819d03220d5c5d8851b0faa092c214841b04b6309a0ccc025002e066413883cf099609aa0ccc37700ce02e4008815d023636245a08267187a04b4082845100d6305c0a2856f038230fc2c181b917620e2c0cc8c2a84e302e4008811b1b12030c0e3853504d702e4008811b1b12341c033815d16821842133c0cf018615e46718496825b019c05c801102ba04b45d8808104b201ac60b811b1b120414061805d004a005c22880db0f960f4421282671d9207142b784f702fe30fc41d8865012a06e430486430ea21c943698283051e0df2133c7cb0996019c05c801102ba2d0400b80231d22422c100412d80ce02e4008815d1682046c0968d8884b3019c05c801102ba2d0408d8d89007a01140218bb1186e3034096c12d1f92184205cc105002201a403380b917b603ec1338c3d08a209640dc84d504e230ac1358067017200440348bdb04ce30f408283f7186e096426a83bb0cca3bc41d087cb00ce01a45ed80fb018612ec095817f038e0ffe27b878884e3019c0348bdb00d6305c14180e11c6d09661d080b900ce04141338c3d00d6305c0348c3f0ade09641ff881504e20cb21ffc067187e) (q (ReplayFast.packedGroup 6 0x128429d8ea4980f11b420e4c058a721872252c4a3094a3f62601cea10c0d3006249844697ff12a44324bfd9d32055427a4bf986b618725fac29504952bee1d3841c95ef2bdc57d4bf3837a0e4a5f6c4990ba62fb25f8c47307e92fbe08d8ece97db3b0c2684beb82ca14425f3c6cd06fd2f962f885f514bd2f8e08f82ee97c30e9c2104bdf90c20bba5eec5ad148510ce2d7899a856f0adc11c40a58a6202941e5844a83130b4408f843303112f662c08bbe948316a45204bd780b62f5602b84d097a70aa41bf4b0d89362c325e8c5351dad2f1e2318bc6979b016c1e94bcb85a233ca5e4c1230b952f1e247841e978703940554bbf87be181c3a6872b0b292eee2d38bba935f0b442fc862a931316bc4c449ad935a26bc2d78b04935f16ac4d6c9ad0b4e26ba489c9130b4e2efa489c91312f92f062d789c683db07b4434c8691cb12efe2d78914977716ac4cc49138b56244a5dcc2c90b912ede247857a97572eac5dac9890b5e288a5d9c2cb1f4d2eae2d385ab130d2e9e2d985c8906f0b4417443b3876620da57bc5a90b5626aa4d3c9a715ee16bc4d4c5ad13512bde4e085b115ed2e962ef851a95f7271c2d88afa934f16a42d385ab134d2e8e02980ac95cf16a42d38ae696c30aa413a475f824e172e2e5875e947328e45964b5d8b52169c57c4b57824e172c3e5479b88c61e6a581c46308391b2e50085a91445130636584c0954b16b454f4a398b5a2bea474c5a9153921ce4398a230b5a280a441c3ad08d6107243ac5a70b52256a439c5a90b4e2802434c2d11ebd21962fe85e88f1b0d3c3c647cb8f96181a430cecd0c1121762b18e9f0c0504ce29883cb026521661ae90c690ab00444254839802220e2429c16520d52136017801f027d20ae4158b08907b0b44176483b9eee181a415c5a7160d20a62d38b20902b0afc13e47d1891e1f42406cf970b91202e2c085f119e51fae23782a10fd51fb630e85ff13ad1fae128803108451f9e1688fd11d7d1d7e30387470d661c143af47e19ebe18223edc85708451f5686a8bc48fa30afc2e447cb8dce1d1a3e4c49d20be3adc25e47bd8b4e28e23dbc5a715491c76388871c8f6704847b247a78bae18423d0c48b0f3711bc2e4478589361e123ccc2c104f91e4e74f86088f1b0aec13e47899f1e1c2a3c2c5f31db51e0e16185c88f0300443f9477f802221023bdc94d0b4e253a3b9c0c504a200b40ba42bd857a09f23b7c4531e411da658085a716051d9650f85a714411d7e36584be8ebb0a147da475b944a169c51447598b4e27ba3a0c0df19111cfe297880c82db0a140b6473983663bf239bc1b31e9d1cc623790e28e37018c86f46ed83721cda348c1b720451a3e077874a8ceb03c481b465d807e19d2322c1b510d118ce2f587ec8c5f036c7f845c38532435a2dbc0db2025090e14582428b27116c3a0458388ae1cfa146c28d0e7109c622782708ae7043c7ce456b81d2424a2b3c0d70e61158620f841d09560e9c26845478a2a20aa2a1c59107451456041808520d511e623a82a101a510fe23884e31fad10ce75782ea880707043eb43ff86de1a8a1f0c5fd0c350f660728fc6876b0e1486443a397ca18ba1d0c1d510510e262ab909686c727dc566812712a5045e08b851481c7074414782088093038c02443358956146a187c3a51cd109c61ce8427081507c60ef8ea2829b40b41ba4145832632340bd412d8a5e3992082c0372161040e047806906560c8c0f185e9076a00ca067c055015503360278e7881773a440e2405d8afa33ca012c5911915004603480670176041402e8011004a2cd45e98d21019a21ac2804025819e030c012801707f20514081849707420332081c3f907f6040c0a286108207030c03485350206071c6a34103828a01a4690843b1a8502e629a81ae8023017405d810500d2019c683801107f22f4a008c0b900ba341c0348067017604140088bd31a0e01a41fd8d47006e183403480cf018601ac24b8d21084a040c0a68d3b18ee08cc11780d71a7e0cd469c410380d218346908d4280bb02ec05c81050022040c02e812c828b01a41878b6280bb0fe401b856d0af2017405a806900d600846a18d3b1a920534119822f036a31dc69f8d391a6205d40bf875880bb0fe401b856d0af201a4035805d1a8634ec6a4814d0466117463b8d3f0102035c14186510e4a3ce4347863700ea08bc69c81d104be0d8c08f81f0825b040c2bc806900ce02ec5e9410380d202ec0338103020a03341878145018618440968e9106ae07145e9412d8176040c08280cd061e05140348067017208cc5ec822f17aa1844012801704e22e8c12f87eb0ede04b43ea84f707a50bde323869103e509c6061806900ce005c055819d17a504b62f986030e9e19cc0b04103820a02ec06680690172004401b83fb1a8e01a40a2830f045e35441198d6501ba01a40358d59018618441c481c5176a05fc3ac8c82819b01a43d383f907f635e205dc10500da02ec06683f907f6040c1388bcf0ade15840dc812c84e3041406683fb00220574676874f0e4609c2081c103177a3482135c5eb0a01040e00880bb0236033c061810309fe125c0d2c85f0a01066629884d082070044066815d0eb604141fc80bb017215b4081412d8abe0044066815d020a0fe407d845d09aa07d41ff866d0f0a1c6c3d081990a85) (ReplayFast.packedGroup 6 0x16bc3f44d0f803200a41008ce71a1d21e62d685a910f112fe24e8121097d385e72c8eb51ca5384e044808d21f5367e044808d1ffd339e00c802919cd343e1ab910c99cf0afc1004c0b84b6095c6734baf82d6367a5d6c15d1a1d2ea65d68c0b175209545d74c0b84ae096c60540c981921dc41ba423f847e1f02708c4d302ad383e1a7906698430cf426c4c098e5e33ba5d6cbad1812097c61042e5806200bc1724e0d805e12dc0ba9054882b10542a685189c1709ec073c0e7015938261a981fb04e9381e2ab8fca9bef0b5c08e82ea9be303ac8654def811a022413c87709bdb43f43b84deb8bd613f23ddc0fb0372053a393c17f1b21163639387bb0ba216326f3c5170ab9379606f80dd170d054607d81509bc301ec6efcecb1a413776141820a9bb308bc5a04dd7887a414a6c8c0db1a4210a46c84dd59e7202526e9c215047137460db8c9e8f67037c3d94dcd8b4e25526e0ccd51e8536fe2ad901a9b7b17ac7cc4db992d2048c4954db582aa36ce01682148c4703843114db185a62d8611f834a86f30d74729837904762d826d6c09f04f936ae2f58357205d36a627183ec9b4f0d3c1b790669b4b00747f14d9b81ba3dea666c47519990aae1558f7a98ab17ac62a4d958a4614bc0bd4d7b8c1e09e2647cd7b191d363612f80d91d290436084810d0a35362629984d09b0f0cec80b4d85891e409a2a1c45f0a85360e06b80789b030a841284d7f999218726bec5d309b50db60ad836d0d4535ee0c08d8a85ef00fc12f82f70cb935e601681389aef00d40494d758202053a6b9c10b027135b61a881aa9ad343b41254d5d886235726b2d0ed04910aae35682aa9ac70a3c3924d5f806a01da6aec46315f535660ba8d55803635526abc2d9068d188e14386228d43074c12a86a09aab00bc1e84d51821e055a6a7c01b1cf100360068d4980261d526a3c3a7180d35161a782bb04e9350e7d982389a83148c2a7851a9a7f14941c44d3d81ba3e5403c49919eb6264269dc44f090534e602d8200826b04d48524d33869a34ca4bdc5a712f534de19c8ec49a670ce480b4d2f869e0b0c1c94b5d80b6328a51ccb5d147134b604580f31e2934ae0e381c50a5a0e2a694c18f02ea008482c4d2781c2120a691c05f1f1132d60b78cb500ed348622b839f07c5347e1c086109a3b06e47ef4cf999f21b3219ac5250669301660285629a2b0d442f5902e9a1b0d6c6024d0b81ba01e2684c5390ac5341e3898e5a99f31afc6774cf7824e3afa67ac2d119b133be169834699db1c4c76a4cc79bfa13547014ca18bca1774199462b85a618aa62ac5250c21314611d8274978f2f1c8284c4185422fde87682508c5b074431680e297cf02a462a4a51869a310232ec0d90cb9292e2948c50947f041c0ab454180c2150240ec0611e1d1f5e1a8909c8f670ff401d807684cb020c5fb426384c609945f342b385820acc0694715947e207460a8a5114c228d43d98a470a5613dc2bd8a4b0a721f5c38a84a10a1a05ac498911306ae263c410c5af14b51f5e2f990628f6728d451f881d182a294445c87b3149615443eb8820982b148c66347b394c217cc51a88b919da1ecc60a893113ae17b47634c1599420b4c60a4ced8a5614bc5238821999e24c240ec5c11e86292c2468821103a1254530856d0c3e0d6c6649075147517162e2861e99c7049c7b04ce186a618421e7c059079d337e7698be59d5e3d8251fc56f147e208440e861d20360d6c66e8a3b14c22f948394cdd8386332251fc5ef0bfa297c5308cdd149615bc30f8a3f0b6643145df4cdd94c2337451d85ef06b641ca66eca61038224c42f785751172422c51a89d719b70b4c66cc11f1d9d33562de907699a716fc30f4cd1882a1462667c49d024212fc75c8ed2999b0a6c86b4cc986e2034a663c54f0af51e6604f87989987022404784489983022c047851e99730cc410c8336996f0d440e08eee82db03640b64cb58cf218e2659c3510382412a259c059027d0ede25983b6856b09ec13e82b504a132966c18bfa8f83384c3e08de69947023c6514c5182e631423ecc4b10fb118be020862e99470e9c0194c9f81f6053a64ec2c304ea3efc1c94c9b9916262a318c15706650ba631882e8992b11c41f74c9385b61f62586cc070a3d2bf657e8b0d15fd32461998c8d822617a2645c9e7047e28a2644c2dd05be00ca629c2e11911303e2588c5289af303c26b4c8985c600ca641c467092d000e031800288fb11f42b44c81826a0c0263fc601096a0b8c2f44c778a5e1842085c10b021a17a262bc0c703990cbe171832e98ab14d42244c538a52146239fd06f01a6027c39f4c518972146a627c09f04f131361ab809f058209e2625c4b70839104e740905108263a1a624ca3b11a2052c5564c4784220cca622c3a507e1310619f8eee878b0f1462046fb8dde1bea620c3c3159530ce297907b0c312bf624e84a115f92ff6248848901a527fe2d689fe883f107c5fe4c319d560e5a617c3c909a107e60fc81ff006530b62d58abc9853270c2d58b2c984f16bc2d389c6979717d45e549b78b5e169c4db4c0f8e1a1d12358cc0f0d6130962df8eab17e6034a60fc2d102460baa60ec2d10bf61cb260dc3c3077530661bd909f05d519be359866e982b048c8824c1381a20a84608c3e10aba187a20fc46d083d303e388850c981b))) (q (q (ReplayFast.packedGroup 6 0x31a47418e310b860a8c63a8ba118ca31842078c6d1ce631c4273836d1e45103e27883f4816f02dc63684ef18de13ac1f640b7816e31d40138021081e034c6d98c6105121a9a277c0b718ea009c010840f01a636cc630828909de31b4353cc5d01aa38c486085499d46150c5d044ef881e00bc1fa80b718ea116c0138021081e034c06a8db318c2018c0878c5b0106044414484d309de31cc0da8507017e1c5c2a444118ea60c0c7ed40b7804e008420780d301aa02dc6348db318c2018c0878c5b0106044c144802f005a185c63981b51e9e31bc22c90e11ec61aa4775825118c63e8c181837506ee3aac71c440f9b6631843798eb718c61134031810f18b6020c144841118da11c4235847318e631bc63a81b50a0e169432c86f7081d10463998c711b6631843798eb718c61134031810f18b6020c14486a718ea11d42378c7318de06d4283839f0cb21bdc2d184108d4f0754226810f18b60a2400d80250b221a7468186e5036a1a9c639839f08da31ba399c6f31d6e318c22680c7016e31a46d98c61021e316c144802708ca3c642338c6d18ea31cc2c881b51a051bce05b8c691e5231c47188ba101ba319462e83871e451a9e06387331cf22e82207c44d005e006c208840f073a10941e88c6a816f043c62d80f9005a02dc3798f090d4e11d42378f5f18e5301e0b884570e6f140c2118c6e8d4f00bc05b8545021e316c0418289036636cc6308063004e00840698c071ec61a9c016825118c6075412185ab0e6d3d7e6378645068631027a7c423083a149c28d4c07980e31cc22e845918da31bc398c73117e1301e7618c6d08a231c4603845718dd301e2498c069d8713c45f846f3816e15140878c5b036636cc630806301060a2401780bf0de631cc7618451089e31b463784f107d93b0e05b810f18b606cc04182891b6631840318545017e009c010844d1d1b034c6a4d0c118b91bce22e8c8518d91516010802701aa3ca4069846918e102de0878c5b036603e40108027005a31d46a480d51e52034c638846508ce118c6368c7318de141c05b86f30b06310205bcf2918e2119c639846318de141c05b8f090e2e05bc2a2817f0abe3a3c62e4d4998ea043c62d81b31b6631840318083051239a47968f2b1d1a134c2758c6d0b2235241f54e8d9b6631840178e8d0b220fc46364e8d821e316c0d98db318c20a24016825118c6340c734c111021e00bc230845508be31cc6388c6d09de39a26d9c31b1b6539361128ba1043e3932620c25118c50cae86b8e4c85130a241958ec318e90cae144827f01f200b47af846908e611d42378c7118da31cc637821506063dac1958c5909aa34747468d20865700b4144827f042a2d44089832b064a31a46208f4e9ed70fec77b4f5f84fe0084013802d01a60944631828105970b2c6324f5589a63f5c636428998c20a24631827f1d6f00b412843198376391c18c8c6885230a4426a85911d6d3d3e1458c629e970a6c7aa4f419dd60e8279bc6ff09013ca606f8ef69e4f007c73c4f1d87ee3ff278ac46108b231d463783ad19093c3e2e08c749dfb037477bce3117413bb67288c629dcb0a1c1584edb8a56134276bc45f08c2116c6368c731b5231ba761c2871d853b3610e8c669d973f5c6354ec981be348a761c21f18c93af663288038466319a107c1b700c20c2c4018f2d1e921a5c007820e9007002400588029d27038413f82a3053e31846318e7f18be33ec7498ea09d7309fc14b829918c231a40ea830b1d6f083c33488629d6b138c6394eb385023a82646c11119193a7e0aa8c5885570a0412a8fc10555056626984d502b139b601682a31d3e08521c1c38318cd395672a8c5e9c7b0fec2b68c709c4f3e1485643e583a20a0c070847508de31cc6378c5d010e11440328ea307ca1b8c7958eeb1e5a08240dc81b5060638f462c4db59d46019463280e1007201e431b86db1e0a36d4630828303a239cc1048c75060611d42378c7318de438469081b9036a134c62c90a918b536d67518c6501c200e403c86370db611347268c7508ea11bc6398c6f010e348426984d518b236d46a8832518b631a40d98e268fdf03ac8608ba11d4600e4752415982b231621f2c39f08ae34841f287ef18ea16441128c608fdf134c7598e6d0fde3162736c4d301d613546398f3d0ade3ef42ae84fb0a66423a3f7c0eb02ae35440ad87ef0036316c181829b054e0a841528e6d18ca31a46318c6118e203840ea8eec9d67134c23a8c7309aa31640ab8eaf803639ea752c0df00f13a8e1fd83f717423cf46354ea184aa0aba18dc31b18cd3a7e18b8c669d330fb46364d03810a340a74ad0a318c539fe7308e7381c20a441fd85429ccb10c46354e61974239561168c669ca7185c63481b3036e316c62c851702f9393e10c8c669c9b319414380e107f6150c725cc611c93088c6334e4782aa043c0ad8c5b036a38fe2738c729c7b412462d4e398562319271bc02518d938c611b8c669c5b16441cd845f07d538ae8438cee9c5315bc27a4e0986ae027c0d74d4d81a633547d8901a98fb0afc7044c7998f2096c12a8c7c98f331e412b8d4c991f323c66b4e27850a348a643c0df190e34ea712c0550bd6424269dc4271a75339e673827a9c433dbc2414dbd80aa36f270dc89312ca048c49346bb893a1aec2854e19a1160d4409e47e98b4e) (ReplayFast.packedGroup 6 0x31a4718856f0c2e2e8463a81731f5a31c47398c6521ae0e1c62b41738ade0314068855d06e205cc0e54221852e02dc62c833102960c0c1108c69053a31b403082891e5a18ec1da814918c202dc62c8061051200b4681875518c6074412490a318be3dd412983771dc631921dac3df00fa3bda198c22118d2089c63983310c2e31d2110c29d18da02dc62c814918c20184144830b04420e0c796863b0d2e0ed41ef80e300f2398462f43b5851205243a98c6086630524630829d18da0a242c88753052f089c639802518b600bc0438c6f08da0a5a110c22718e6009462d802f01a20884043832b98de0a5e28b84228443052463080b718b201841448f2d0d2e088463a82a11f46318a110c29d18da0a242c8820c8293052462e421d804a316c14e8c6d0a06145c2c18c6e8293052415182a501a203141138c73004a316c7de856f02e60f842ae4149844e31cc05b8c59051203e4016826d02920e0c10a83031e9206dc7368c6882930a5c14e8c6d0292393463a4149816e31641958149052e11dc1138c7304da009462d8115053a31b403082890042009c016838308ea085439280d30c6e185c2ff8cb90662317c10e82210fde03da195cef7016e31642698297044e31cc136828901f200b420d83b5036e317463486170656031c1138c730ade00b410a83ff03990cae14e8c6d0c2e31d40108027065513c62368de688370a7463683fb044e31cc0128c5b005e021c0008c6f00ee11b428b841b0c82157421286ff09df157c24043b5903a0c0c10a4297844e31cc010802718e23eb462e426d8042009c06a8f2901a6119c638424785460852113ce4b04da319414e8c6d076a31d42c88297016e316412382270ca10a5e14e8c6d016e316407c82950532318c634830b052e34721dac26d18ca02dc62c81b9053a31b426a828901f20a6c2a283831e92089e1818226870700b40428c40801b1644006426d9dfa091e05b8c5903720a7463684d5051200b4006859118ea091c0428d8118c5091e05b8c59051206e4633829d18da135407c8f4906060c2c1da8c5c801b417400683ea804b091c0128c750042009c14d854504da034c148c0f118b909b60128c75016e31640d88083053a31b40308289089a11bc23a84690cb231bc6398c710dca0e7c26a8f6b07c5091e63280b718b23924630826d18ce0c2c6348303048e0dd4146c38518b909b66328247053a31b4010802704da31941468c691dfa009463a80b718b206c4041829d18da0a2407c8f4909aa185c639428d848e3bf4016828d0c8a3102146c29d18da0084013826d889a114474642479dfa009463a8e4918c202dc62c81b1053a31b414480f9005e034415382a118d2318c1858343048e301c32240259c92318405b8c5903620a7463682890b22117c012826d18ca3bf4334830b09de31a2136c02501a20a746368e4918c2164405b8c59036203e414a829918c631a40ea8eb906860c2c14884d3051a19a463986951e5219e4638826d02e1009614e8c6d1c9231842c880b718b2195c0128efd0ca23194113c30b070631a2012c29d18da117c7248c610b2202dc62c81b1010601841448f630cb23bac3728669044e319427880251742004c00283eb02963b82113c0b718b239246308c67053a31b422f81b10512020c0308f631dd616441138c9718bd19a614e8c6d08be02dc62c81b10512020c7248c610b221d4a32bc29d18da117c7248c610b2202dc62c81b101060a2418187530ca30a7463680b718b203e4010802701aa3ca40698c7108ce118c63986ed18dd191614e8c6d016e316404181b101f20a247a484d518e601847b186c70ca219e4800836702fe0ddc3528c5c89df0a6414f8c6518c63bf468143b5876a31a2207c0b718b20084013840e853b00bc14e83ee88233a2c31e807a881f3ebc07a8c691f360c2c63043b5870a3f0a14ec29d060602dc62c802f005a0344063821518c20c2c6348c6707e20ed462e429d816e316414480f9005e103c226847108d611946398c6f18e206e40438f291e92134c1f84079853a01e21b6cd0b053b001410442978cd20e82123c67b0d2e0754087c30b041102de14480f9005e043c62d8083016e0db41238c7505360a9c15082a518ca31a46318c611dfa0d0c031829718da3b0c639873118de191422c8efe852f02dc1238c75054a318414b82a118c6031414d8c65054e31a47d18c670606043c62d83431dfa056c1178c5f0d420ddc80a81cd18b90a5e05b824718ea0a946308063021e316c1538c690542318c1a1829b18ca3bf41b680d101060a2407c802f0d2a1a5c33c8c071e59091e1238695016e0a74632829718c20a5463181d5082238da207c02f07dd091e0878c5b016e0a74632829918d20a546318343052e31840ea836d01a20a2407c802f1e6a19e412381710b4a1cda14ec29d082231b214ec40f18c238c45d0805f021e316c05b82a318d20a746318efd06da0314041828901f2117c7b187390d5e05fc2778377038a3172277cefd1dc9103e77e840f18e6118427744f19dfa164432b8e5489df0db4031810f18b6020c1448f2d1e563d8c775841118da1644012875300260c0c1f584d302b5104605b80d11dd1103e7348efd06da043c62d8083051202dc068802f081e31b42c8841086db02dc06880c5021e316c0178021004e06d40d98c7318ba)) (q (ReplayFast.packedGroup 6 0x3184141829709a6083431b86db1e0a003410781490416004c1f3420f852e134c10686370db60034632815918c20a0c782802518e211441f18013041e0822006c20d0c6e0564630829709a638c45d083fb18e20524273800d18e50836012815518ca0564630829709a60c0c71f82831c622e84002845d18ba4304751822106da001c814869c82b3009418d8154801b117436d80051c622e841f483fb1a9100160028c6d02b20034238822718e500360028c6d1d7a39246308159001a31640db8c6900da42cc63182831dfa083431f86af1d42319c1178c5e852f00940ab420d852e0834638800518da38c45d082891d950a5e0ac800518da0a5c62c81b91d690a5e002819389d631b20acc20d18e2064c0028c6d00da3af47248c61050638c45d08efd004a0a5c631829d18d600ec1fe82891a4618dc043800b1e0a31bc104846b060642cc0ac8c68853b001463683a5000a31b41f7800518da0fc475e8e4918c20a0c77e8e311742017c0c9800518da11ac63780871e42094c068829718c62d4426f84e91ad10a5e1068c71032600146368ebd1c9231841418e3117423bf402f808521d63cb438c863b051231ac1d29095190a31bc63a85a50b710a2601d83fd1d4908362e0800518da11940368e3117423af47248c611dfa0a2414b90b318c639c4635803b041a1bc431d869700ea051c7d1420d800a31b423283ef073208346378c7500da0a2414b90b318c616940c9802516a2164c2068503084a3fa414e8c73036a317462d8577032205ea14ec57118b90a2675e8e4918c20a0c77e820d18de38c45d0805f18ea416c354828918b90a5e63481b7037631647fb8c72841b001484a8c6c8327001463681931e2a31ca0c9ced718ea0014636807989c6434a006c00518da00947ce4005804a003405e8004801b00940c983031d3e00340c9829718d238c45d08ebd1c923184141807918e2052477e83a3037231cc62e8c671c7a310a0a3c303004a051c74f41939c92318403c8c7102923af4141820d0d3a1b242e085bb18e900360128005800a384400641498b223c3a006c00d08ae1174637814918e5003603c8c711d7a392463082831dfa0034787414980f231c42338e31174205241fc8e3d1cca125a0a4c07918e23af47248c61050638c45d08efd0a863c3a002cc591d7a392463082831c622e8477e805f029231d42c8845f001a21dc3aa87530e4a00140a587be829301e42e08c7080f30f5c75e8e4918c20a0c7188ba11dfa39cc03c83fb08a231d40a48c63011a0a84069806918b2064c3b0807d80be1c947968d230ca618dc34b800500fa052c1044193836e064c63441499c9231847188ba11d7a39cc63a83d700f2009414e8c69054e0c640c98c59201e022c62d81b50291064e153802516a206c40dc8c5b18e6317404580d310e218440c9851302f50c667248c6103aa02142288e3117420fec75e82831dfa017c01287251e5a194c31b869709a601f4104814b06310a767248c6103aa02142288e3117420fec75e82831dfa017c012829d1e5a194c34b84d304120c2c18cc15718b10a762288e3117420fec75e8e4918c20a0c01281b718b20a5c104869d1e0a18dc685800702ae134c8144297836e31641818e4685130a1c7858f22844f089c633426d84a607c2113c3190372316210ec03b043908861fd8ea4843b0ff4643415986163a7a0a4cf7918e501e66368c6100f2317c10e8c751ce63bda03cc28300ca3ca422680251cfe31d4237847518de31cc043839f1ed605247b187251e5a3bac31b8f2b07c6056418180791cc1052601281b918b238c40a48ba11a421b8c3728eeb0c82083c03c421d855203441f28ba11b6a31720f0c1e106460852107c30302a905ce0438c6e82a70e946424149804a384205bc0f51e950096017829d18da009462d80b7089a117422b832b18e502de0108027044e31cc0a9820f18ea11d40698d4918ba054c1078c750706089c639826d02e60524630829d18da02dc62c8061051200840138e31199a3a8c5d08c650ca6087437186e51dd619041b6814700f9087614e8c6d1d46083c63a822718e638c45d080b718b20a24030817302a609b41c186531a42394c637420f82a6089c6398021004a316c1078c651f7631c414e8c6d02923184136828918ba38c42a4420f853a31b40a48c61044e31cc0a98021004e31747188fad174239cc638415382e60524630829d18da02dc62c8289043a054c1108c750b22083c6348299053e31946318e9319f631c434e86e521ce38b46378e6b18d5054e0688173029231841138c73053a31b405b8c5901f202d47948efd18e23194207829b052a054c63a8c630cd616447a0422182e6052463080b718b20a2407c82a7054231a463181b706163ea210ec173029231841138c73004a316c05b8c59051203e428b8c6f010e08741108c75054e31a40db8f92844308740128c5b044e31cc28b8c6f0a0605cc0a48c61053a31b405b8c59051216441078fa118d2169414f8c62843b03440b9822718e602dc62c80f9016a3ca477e8c7118ca103c14d829502a631d463186650dde08720b9c14918c2089c639829d18da134c0b98f291dfa09b46388c6501a215b4207829b052a157463a8c630b220e84675821c82e70a7463680b718b2134c0a48c61044e31cc0128c5b0042009c11081b718ba) (ReplayFast.packedGroup 6 0x203a334c52520fd0b2e0cb82ca8cb317f46df465781d2375a329c2e3192119462f98bbe80bb17c402e464586e2304a31fc5ed19250ebe1d283af09a116ee23284de8b730394829437d81ca0df22d2c1b11ae915de12b8d7689d301840db8f6286d30a4c1b444d7854241a224dce151c750e163c9856282cf28a41c28a130be6135c510816713e6217429c89e51026059c4f9835b06ba1fb21c2ca29070a0d6c0b38576870b17f451484d71442169430e420786ba160a102c33d081d059e5118a29040a289c76a87470afa1f4c4eb8167142617cc4c4849b07d22792102c53909ae288451481671a0e284a0b3c989145216e44eb85f50bfa135c510825302ce186429c885c82cf28a42dc89d70bea17f426b8a21070a24a44028807101216cc66a8a2701aa15f476a87470e9a1d3c35f872b0e46165c2ca8563040e081422e85390c3a27941ad8d5705b2059c27483448b73135c5108a290fa6169629c8563144e1c843a48ed48937126c2d2438589ae28841a885b90a720e14509853b14361f4c51389d7144615f42fc8c551452282c4f2849b05b233ca1c2c80710120e145da45b9976a202440385b914260e161a885fd1b7e18fc1c28d2f06e216ec66443858bfa36fc1a88385184a0f8231fc2c306a20e3c84d81bd199116ee3cc8f01189916e626b8a211a0e28a22d2ca0b09420c5450d459383b236022c1c2d9062115de40989f289af28a42bb84d7144e27cc76a87510da60dec1ad861d0bfe275c42c89e48aef15dc404880709ae160c50189f9144e17c429585231416286c1df8ed9077515de40488070aee135c40388090af6123424a8cc90b82187a2bbc579038615da2c1c52d091e150c40785779b8233546f5838b0b91150e2968bb689af153c2a88a1b1426289c2508a290a72150c26b89f88a9315f42ca45458146104a2a1c5511cb6284a289c127030910ce2d384328a1740ec28e44ed8bfe18c21c1c4cf070513a60428f5089bf15e4788448380b21ff21b6c36d18f231ea238c14b0539117e1238238889b05ac1ae8ed31102355a20dc5a71341103e1d0861c87d30b6439d43e788a2120a1f2c06100be05821ebc1d70b0e3aa400e8138876b03c469543a38be23d121d0c391071e333430d438380b221341e9436d812231e46a5825f1ab50cc600e802d02750cae06281c48647386c1918121024e22b2191c8eb023e2822058c0e501610c7602a8ffa86373f3430e42a385460dd20d4c1ab00a206a218cc1cb062f03141ba4315869e3152165c0e505570144056429d823e057c3378ebe852f158c38e850a852300c4127428d9856388c1fe8e1e84db16b42d38aee84b307f440a419987960662113c60902be19cc3a7422186a607ec6c3421984ee09f430787eb088d083e2258447041b0e9c211420b8be22c642f885f5149e17cc58585510fa62ac4104d01503bf0d6c40941d7805e007c09c41938242048c490416f912a22ba0acc08f08da034a0a4cd6f1a2e057461e414786a24212087c1271da2130a071c52700fb17b4670403b86aa41b2012c5a71519004e07480aa801f114c0dd8724801b0a9c069400b86a20e4a003c45301b610a4283816f0d023c2437b86490816001c04a4009869a34da002c4e109da078a000ce4b18ce0004141823318c900060028001001231b462e90c108a6002a004c00508a23522000c00918c2000400280c518ce317418b87768017429c63940098002319c1468e311742002c62f81d1000a03540628001001a18dc7828209060600244018c6505563a52004c00b18be074400686371e0a08246338001000a03547188ba100be051c62e8725070a0022006c00b18be38c45d08039000a031c62e90c10512088401d8c6a801708bc6334009810a002c63182590411000600282cb000a03547188ba100be003462c8c69036e000479686970cce1c9431b80c7001231ac0098c61061633a41b6810f029201c400782211eaa208a009c00d18b231a40db8e311742017c00280d500021c9431b800918d63174633821900fa317a000cc69001a316400280c3004a0214043800b18c631bc0008c5f03b22d7463580090c6e3c140878e4f18c100260028e3117420a246a44001810e31bc004800d18b231a40028c5d0002318418580e30d323c14745863710461fbc2698e98800300040428eec800331a4002800118c2004c0ac8c6b1a9200940428c6303be021c637800501862d7462f808318b60024181800d18b2031c71884771d9a03dc03e86370cc6208c2698fd718da347463981738ade13c203ec005018e01f20acc0050596004c0428c63000a352400280d502b218fc357826d055d056671882891741004e0068c59036e001406a8e311742017c39286370292004c1448c6a829335240024013801a31640db8e311742017c00280d50e4a18dc06380c3018200945a884771d9a03dc6338315063a004c62f807d8fde00ee7378c6c8027075c71340018606003462c8c69036e001406a80c71c622e8462e90c101e23194009803b18d63f5c63683fb00fa00040058ef31a1500ee01d828907fa348c31b800b1e0a0822009c005001a316462e820318d206dc06a802509a6180439e833718b6179c0ba8edd0a52004c27187ce802738c45d080052182003462c80d518da42341fd807d0a2e05ca006c00505220a5c0c98c6502b2))))) (q (q (q (ReplayFast.packedGroup 6 0x18245ef87470e9e07a43428723030a062c2b185690366024401f80d908ee114c2178757104e08642e4420d86a60d3c0b7820d13be276422686cf0e420dec2b1835b100911361a9820d069e27643a48e590b390836106816f0aaa0d4c1a7805d0aca27b450a844d02d63b4c4e886830d121804388872f0da20dec1ad861d0a72143428785d3100e0d2a2b2c20d0aaa0d4c1a7805d094a15944f54511874e438a252ced30d0e1d24304420d86ae0d4c48d834f123a083442c8918841b0d5c1a9816f12460d3c48e8601094901760b7835300ba08341a7851113a2272c2b2c5fd094914461a7835302de017430081670b4e27bc2528a1e80bb01741ab834f0a22233c08f894c8a230d3c1ab805d0b4e234408f894e8a0b1c7c36684a389460dea252c6090e9e1c8c40984a39a1a158a1f4c7231809091616986870d063ab4388872f1eb61434287834b0946168c0e98244868f1b3436886850d7a1c8c0c3850f0aca036c1a343e599f20dea02ec3e904a6141402e88130c120d841af87470e9e1d4435f86730e461b4c28a83e50ad2158c1bf80e10edd01761ab851107d20b4c2aa888d11220d5c3b3876b0c121f843a380430b1607ac38283bb1126129402e45118a0a0fa4106855504a6047c2cf88b70c02144447f459f8f7e0b4c30487e110261d1c3a7875103d6169c1af83610d0a1afc39186d320ca15a41bf847b08fe3c94790906b02d61e2a282c3e905a608340b7855506ae141445a87910f2a23cc447860102d6049408e88fb0be23b543f087470e9a1afc35e872b19de0d6c30e86a30a7216cc28685cf094618b42cb450586a60d5c0b7811f12f217c44bd871887d308340b7835706a60d3c1f4859d0a0a24f408f88c08a0b0d5c1a7835307d208342ce859f116618042828ced1189167e08f892d0c02141467689408b3b0d4c0b789df139218041a989e30a2333b4282cd0d102508361a78357041a05bc18185110a0a24f2288c34f06a60834181816f0a2214144ef4511869e0834181816f023e2304282ce590e9e1c8c2fe85630a720c6a1f4c93513b2047c45e420d8aaa0d3c1ab885906a608341f48949123a12744348bcb0b1225321f4c12713d605ac24e82d90bea181c3a386bf07d20d2c2d08166841b05bc2aa834f06ae21642fa83530c0e1d1c35e850507d20834550894702d614442cf8aa6841b183c1a783530bea0d5c0b788590aaa0b64254820d11a2059c66c894e8a0b17d4303874f0e460b6418181c9068214140bc8d8a8a0b16744a589490a0a158a2cec16b13d63364466420d823617d4303874f0e461d1c35f85a7129a08340b58aae841b0c0c16c8d5706960d6c2ce85a3041a2a8c3aac8050ac5083626881c90682373c6e4846f04191c2604482768e07009c09c46b18b4e059a25ec16b0d623d821a4c05b1f3107de0fb81fd00650d1e217844f0ead0c8e0b5811f03272f940c2416f900613dc2aa835706a60d3c307819302de0c8c2fe85510c3a0d6c09385cb0aaa0d1c56d8a89021e0f0c5904347824e1e243e1432386460d6c80a4323868e239c47788bf02d633bc3608ead0e920c8c7b04347823e08245408cdf15fd08261bd86cd0d9e1acc3a4908282df05bc1048a0c82df0d1c3d581210eea17f42a886190c3a22a445088a5054e0d6c0b58709093a12f43e487030e5e0d242d1816e8e130ee41df88a717fa15ec7f5844a868f0d1c45089dd0bfa154430e84bf06b61e221a3c55f0bfa154430e835b068e287466788b0868f0d1c1059072868f1f0c0b587030e121cbc3a79081068d064e40184f70aaa0d5c1a98193124224ac48f85fd0aa218744078f650be2249a0c9c35306ae200c27b8555032624e44b485fd0aa218741ad88091e7617c44b241938abe1d544ba888d1276082c0c98f3a8eab20543aa8944902b208c40a87fc90473b443e148158b9617f42a8861d101f0d6c404d07106473b54191480389ee15541ab8353069e200c4a38951123a2f24445480389ee2024401875f1542232c531811f0bfa154430e82d302d63d841ad8ec0901313dc4f589e913b2228c24e85fd0aa218740b584bf06b61c0c388872f0a220d24403c5a302cd201629c90ee900713dc55a8aa90ffa29ac3e185fd0aa218740b5870306b630223fec7fd1b72048408f8a0c8ffb23bc44b812711611fe682780968fdf0d746ab47ed8aae17f41c4831a8fd7411475881748f7f23542d388d68f33169c56747938b4e23b239bc3c3021d15562aa87368eef169c53c47378eee12c41ab860f212e411c84690950a310e26258860f0c1a155c70383890e6e146423787928aab15542a585008eab172c3aa8939024622223aac127023e22fa2aac7550aaa0d5c30784b10c1a1ddc2ab8d3f0e6e1e4e82390bd21191dde1a785570bfa0c6a3b0cea918fd1d561ab871c851f0a3c1458df28ea71dcc13b473d8ff2146239bc4b10712411443247338f9e1cc62739047212d1c7625885571a7e17f43349047110613d238cca8b12ee287c66d88f88bb717842ed85e717ed156e2ad90c28e2f05d428f46f790522c8a379cb170b4e2c6a1b4c1bb06d11bb620b8e0c8dc70d445f946c988aa349a353c3510f3105b60d9816c8d4b115c77d46a188a23c72151c32505451a762988c2e882b148c20a4699867a369a0eec1dd1a711a5606b8d5e8d0300d46c1466f8a5a) (q (ReplayFast.packedGroup 6 0xce61bd845301c20a140dd8f210b62193a0efc1df002220e41d0833b10220ce442543a180221e5c3c083a1077a047c3da8dab07ab21142d787c4877b0044424884b0be2181c3a386b30f023d8441243a18022212c3c0879717921dfa1ccc54b0f9d0d860f4886886bf0d5c1ea40b5816a01da1a1c1fb0471077e42a883900220d0c035806903be0cb21a1c34310210d1e0348067194a1e5a1a1c011067321644124177895605da18dccc9081d0c6656f85ab133d0c3614f85da860b335466483e085fb10a42b342dfa04e0122151c08b01a50a8622a8622851718341cb426f880e1aea12ace5709a108a625c84b70065085e01f827883ab12542e4416d842208e2097cbad186904a63508ca920790416046847881fb21b430140bf8bd64012059cc0b000102ae291854d0a39018668b80b300c204a41a9834d017e0c0c84480ab1962411c6d081811b96411c6d08e850656071461e906901aa03c470e8e2302da15dc717864705461a5c7d18e00817f04a41a68353016601841738d17020a044417e80ab196202fc0ad8fdb1f9d02fe8238da1030200f407e80831c5e06cc12a867b1e12197c324812f017e38740b683430516388c3d8892d042e08a47008c3d03aa0c1418680d70cfa005404a8585093e0ef42ea40bfa08e36840418f7503e241a41508e231c0209fc72280d900c602fc2308fdb1c8509568238da11c5e400470e90690542187c30d84f302b5087e17d82df02a904a617d82df1d8a04160aa806180c2041418081fb015504160828e2300c2372c6b780b306a60d347e483d91e1a37a417e9089003630f40a485e102ea36840948e2f063215bc18d41299b3618dc34f80dd0ec638040f88e1d03a60954121410580c235bc0598d1704de0c0417e908906a60d3416e8f0d17ea052470e90b71c5e1a4410f8e0080c302cc68b8cb100c237a418082fd21120d4c1a682df05ba05d46d08181020a388c5fa8e1d04b6242c486890f06ba42dc71741059a2e32c46e580b300c20bf416f81751b4206042f085e706020d341a98d6f05ce0d1c19c406183f6345c6e58d6f00c2388c7ba82171c3a380408281290d2238ba094c38705320dd416d85ff06650416114814880c3345c658803d0102372c6b780b305ce0aa406c806103b207c483482490542380413f8e2f1c8a06dc18581051b4206040948347069a0e3a094c0fb1fc23c1a082cdcb1a2e35bc07d80b3208a05e417d834d068e207422d846106c101866588d171b9602cc1738e1d025206046d08175022a0bec1a68347020a387412b8d17007a03643238097084a0b9c6e58129030236840598175022a0bec3078179005e006c6b7806106be38ec1cc82970372390c28b8e41209a0f4471a439988ba115c1b0ce430a2e39021afc02f1106325481d41058c763a140828c3c868f3a140a4412984ae036468b803d1ade03ec04986470cbe04a46f88148815702cc02980ab01ca372a059c355060208c41aa82fb05be0c040bf8d1705ce30f402f803706be35bc0a480fb0252196c330863d00ea01ec08280b301ae00447118cb11eea085c0448e1d1c020d1c0fc435f86aa0bec16f90a502a90d1e1cc90f8867303ec06c803d171a04a432d865f0cc6191c04982571c3a07c46b28e01208638ba14bc08505023cb2122c7d306de0ce41d0416f888e033c2214169984e30a2092c357089904762ff854f0c390176250853b0e1d00fe1ab805d089a05bc02e85550ab600fc547811d023e23f208eccdf163900fe01f805d0aaa1bda01fc11d02ca156c01f812700ba183c0b581250e161c14345871f03160244539856308fa15a429c8a7b08ee111c22586590a21049601f855b024e1f0a08ec55b007e049c02e85550a261a1c75687070f86338c544403f80ba15542ad803f15fe2a04191805d11dd00fe2ce805d0aaa156c01f811d02d20492106c5ad15e105a6169811f064630641ae8a52824b04940b588f6824b143c45d411d807e12a42ce816f00ba0d5c2aa855b09a60d3c30782530c0207240bc816911ee1e7c48387a311b205ac66f811b024a047426883e506b60d841af861d041a14e42738d8f048a0d1c69883dd030e0dfc06c86de82d3047c038c59f1ec100fe2aa805d151216742ad84d304a6232403885d305a20b5416b8a370c02047c2cf82ef007e0fa4368403f823e167c1778831106a0dec1bf835b050a301438f87210d0a19c40c2818b02be05a406c803f10c63d242a08665052e102431243e98ce61a2439183e880e3047c41882eb18321adc35986730d121c8c366818503160dfc0b480d9050a29cc23e856302c614f403887568b3f1acc282459d80ba0d3c55f85a71585159680f87c28ab70d4c02e875a841f183c107450f86ba18d43f7444d92fe169c4c142198b4e3d9a106c5fd074a156c1f7405d841a01743d2820d069e05bc10c8a6506ae24f402e8a8b0b5a18245ef874710261a14226818b050a143632e8f1b1e5d0866106805d069e086428686eb145514361ab805d041a0d3c10c893509a6094c1818a670be21f2c30387470e9e1a143398723117a0fa60b1815f030a062c2b480df0072218c21787f884330d5c106805d043208241ad850d1d9e0bac2f783e90d6d14362e682d10c0e24b43a7860107d108662aa820d00ba0864226c37f10761b342e68cbe8433082414282a904a6) (ReplayFast.packedGroup 6 0x196418281bd0a811dd62cf83e08edf2c143af897c8bc717c42f1476ba08a050417d4025804a2a2a3b3c767131a169c4c747678b56208231ec2dd0c79178e2f985f51491177629185dc8927124c13a45dd8bba178a3b1c0e504f116c62d8899d0b5226822d8c5ab0b622b223aec11b031511ee2b4847f08f63c823abc53118011d260748ba28e2f148c38b426f824609ba39ec35f11d1178e2f1854f0e7a01a239fc55301a51a8e1b985bf0d4508a611485188e671a0c2bd472f86aa31da38fc3590f0d124e5d182788917124c24580d282173aa4085471d8b5626fa38cc5a911c11c462d785a713890ce630387510da61d3c39185630ad20ce441d470b913616ac4804707803602ba27ac4a909e911b619a846d0d211aee58889b1150636c450841a9835202bc6b6469f8742356419a46918956149438b81090a3d1a2e2f584ab0bd1192602584d08c63014413e427b807e09ea20cc137083115360698d9520f10c76221831d088d10ce2d388f087ab10cc1ea44758fa611d41ff44a588a61d7220cc13100650f760e1833d058e0e521ecc54d0a321054201841916050f566168998878b194c3184389869e02fa1a3c357015214d40d542cd8382002a0f6c53507b901b603681de83270b3475d406d80da0f140c9806d068e0d3c05f81ec80db0d1c0c98d1512a629bc03689f705a6235408f8cd90d7612942fa8ad7147a0e2462a406d87aa2b740c98347069a01b462a80bf0c922b5c5638e5912a605ac3a3874f0d0a1c8c2b4842f030d0f560c983470bd614ac27b861121160d4434f43198aa60f620c9c1930f7d077e0ef8ae083270f540c9834706321a4434546cf823e1e92348c3c509fe00fc05f8c550b5a27d4536832315891a2e0c983d502fe2a6456e8a6f13ee1aec08f85fd00e10c6618c83c5068e01f429881ed06330f540bf819303920d1c3678a3d067613fc18c871d0fda02fa18cca6f02fe2b5c0bc816b1b15064e38383d5068e0c644fd8a73023e1a2c0c943198e0e0c641ea834709ee169c53881670d222b52383c3470a5601f41e28319868e13dc1ea817f06321aee34f8a6e86330d1c295807d06310f561ea86ba8d9f2a64570885914dd1aee6e6895280db0d34423806d14791a2e0b2816b0d162b6a35bc4b904ed1a7e570895315a623544fb86918be6336a345c4ab1a811a0e06381c48cfb0c7c11c467b8a6617ac74846718ce219ec2148427195519ee719842d195d19c66588e41085638d2330c36f0192170a327c64f09a1197e76e8d6c8cb70dc42a2464f895213fa14ec357053918b6316849f01a603a482546498a6617ac763463d86620bfa182c659060909560f482bf06bd00460088254820b004408242a380220a8a18dc011063508a6008822883ef00440fb463580222eca0acc01102b118b600887f6860b0044182462380223c5a2eac01116b902de00880b6801b004400645d3802235322e6c0111afd0ace00882b28b87004466445a3802233722d0c0111a59167e0088cd48b3b004466645858022328a2bbc0111865156e0088c888aab00445fe454b8022314a2a2c0110e7d15060088c3083f300440fc4517802242ca289c0111f3d144600885c289e700447cb44b98022416224fc01120dd11e60088fac8897004474143e980223aaa069c01101a500ce008803286c3153c6a08c4b0a390d1e1f483470186149c1ea836106c7155c2254361868e030c1ea8363078a038c1b04363868e030c1ea836301c60c621eac0c303b20f52204c3510a521024308444d80fa269a0f6c5ad03d90d8e5708ad306c61e12225c5fd0e65106e83e8068881f00442ff8c32881300443d4854f0bae30ca102c5ff040910160f4878c87b300443d7848f1f2e17242a28cd4868f0f541f480c303b20d1c20283d915ad10162028dcd199e1efa202c953199e23521f4c7991599076673385d7057e0d7c3e681d9053f09446c0829f0c350f761ab80a917ce06b42028bea87b3169c56c43d586320f162d7841a86c3169c0b389550ebe2b8a1a3ca6f0b4e29c2102c01106de08121a1c05507b10a76054827a848b004480e90611019030e0618ac703db169c56441df8b4e2b8a061c5ad0b522b7a036c0110bfe0912035cad1078a2b82034c54f0c31019e27e85fd212e41243e74023991a055a010c52f2115005e1cd83c68023077c16480170042215427b852b0046077c00887970f02210c0338811067a329a033ce5b0e8a1ad42f9801103be0b4467a814b06221ed414e835b0015008e84581de8043005c0ef80210022215419e833f102213fc3c085f509520b445f7801103be0cf440885f50f2e0cfc3c08cf50f6a36240118f5906be21140f687c48047077c008833d10220cfc1b087808043005c0358067004213fc254806904720d1c0618023038e36246d58d3880d30d0c00883d480432154008811b00d6019c11c81e900da204472c87470d6620f43c0834307a9005e42a83e900d2077c01080170a020f7409d43e983be00443bf833d067e1e5c40887f30bea048c79d882480db329c0ef40698a0221540ef806b00ce0f7400888410f6a08e403481e916ae1fca034c1df00da01a41a682fb072e179c2f08e2909f90f761a88f3286132f145f48bb1186e30ec1848c3e877b0fe46ed434383be01ac03382bb06850a760ef81c1053a1ed21d0c525211d))) (q (q (ReplayFast.packedGroup 6 0x7460e887a31bb90bee20c82fa86c3148c1b045cf9b260fdc61b451f8b4e26ea26ec3fd1b890be617c82fb00ae39da26dc059090600bc09d44c7898e17a2211cd8508463a1c34185428633123c18c857a898717fc034430b89560c2c1d3851e894b0d7c14e829517ed11f62f98bd88483090441943bb8bfe18720f6c7c30776046c0f642dd85ba0e8a23dc08d0112339c13c43e186b643ba1eacd9f09e636b406943a38bc23604186861a870b21e4427437981be01da1aac58100b90ce6573875f10e90c463cc85e8861712ac586833485e3169c52042c58b4e1c62101c5a7115505862ef861c8243031416285db04e901be2798274807700ec0b08a5b0ece00ec0b08a3b0c121d44369874f0e46206c40f806f04a600fc101893110260dfc09085ed14be17c41788a571cba2f72178c2850ac60ce40dd847a8243058401d88b900de00fc0b3811f02422f7a101c2bf0076058410181fb06be2f72101c03b02c222e40b38bc91b56291a0b0c03b0ece0bc4037820302c21fb41c242038406182401d87bd04a61d3c3a887230da6169c40b881914aa158c4098569037612941bf42f180de00fc01d81610c121d1c359831103d2169c49789d317c622da0b0c03b0ece0bc40b0835500dd0bc601d8dab0ecd05860b0820380761d9a0b0c03b1b56169c0b08a4481c73aa4432403b80de00ec7a69014807701bc01d80e30bea180c3a886d30e9e1c8c42c837b06b61d5454640e387aa01bc071820305e20c2c1bc838583f600fc31e8c7d1b023d0a085c10b02750de60fd803f057e09f488685f50c061d44369837b06b617f403e87750c3a028c2ab853686170bc4071806f0bea12a463e85ed0c061d4436985fd21da0dec1ad8d8107c1080e071806f007e0afc2fa803b0c061d4436987470d7e0bc40fd835f06f2080a178c06f007e17d401d86030e8e1acc0b38837024307a418840e38bea00ec30187470e0a2344071894f157a0bc4553812109860f0c54d42f180de00fc15f803b11a217d430187470d66038c4a7876d02ce07ec13e80910d0a1fb455c83850a72061c0b28335156605ac53440e3807601bc55e82bf007e2b0407181fb06be2a92071c16706220b440f483a28077179c037803f061607ec15f827d01c639643a886d30e8e1afc1bc8c7d0bda169c01d84bb06aa18f4178838d080336042e44355807e17b463b850081c700ec2fa85a70c061d1c3828355080225344678121098612fc5578a99077e038c54e440183f60afc39e43558bea180c3a386b3119e307c4f743118682081a01dc03b0622169c42c8a7c86231edc01dc31106aa00ec2e8435587aa00ee037803b0b4e17d430187510da61d1c35f81fb06a6384c1bc881306b60bc415e877485e316a453b403b8b4e1fb42fa86030076253441f874f0e461d1c34281fb06a62adc54c847d153a0afc103827d05e202443ae82fe807720fc0fd879700760bc447443118bce0c2e03785f50c061d1c35983410616169c188885913c10c4601f883703d2081a185c06f007e17d430187470d660d0410381e90b4e1e044f74207857e1ae2101ca910b5a29e2037c06f09f905864e98bc9116d052e2f6872e80df058403787670bd604b427f406f80da178c03784db0c061d1438686b50b4e233c55d8aab029616041ef8bbf09ba0c442d9853906b6187a037c3550682173c34885810f6a058429985e30c061d4436987450d6a1d3439586e90e8e1acc38e83df0b32080c2d38207106e0c2c0f483b9080201bc5e98238840f22ac10389e08e3b169c38e435582c20d543ac471d8b5626c2348c5cf0f6a169c38e45cf8f6a178c30186910e8a1ad44808b11040e2a4226dc5e30c061d1438686b511a231245568ac107be0c4426d84dd06b6173c29c8bbf0b66187a3dacdab02c11d663c384fe8d7309d413e8e511a850c2e3a386b30e8a2fb44d7416182c21d9c0b0830b0bcf2eec2e8c5a710b2165e2d58992861705841ea8859132a16bc548416189fe1fbc15f85e300da058418585970bce16a42e885a7116d17462f18cdb19b228cc5168a2f0ba2123c5d386508bcf274c4ea89cf0afe16b432887f31399165e2d3892e8617059c49888b919b628d20b0c06d0fde0d0415f85e30c061d1435a85e70f6a05840f485a70d72278450889ef040e22aa0b0c1610f2a169c4618859119d058630185a9057e1d3c339874d0e561f142c08597040608e40378fb304ee08ec3ac8e171142204c18581608b2f16642cb83df0b663d744fe47c593e221644f147b58b4e22444b6894d040e24fa2f3c6030e8a1ad43a6872b0e8e1acc0b387c90dd61ed43e285e707be16b447185490fe7123c5d347ef89fe1fb61a987868f9325f4480876d02cd1f164c0811f12091ed64b787b1823e23c218cc54f06311eae2478e748d3b12b434e47a3850636323cfc34f19391e562fa8cf4800f06d400346918c121d1435a85af133622744c789b3040e265210cc2190fe1179e08f896f129e081c4a142bd81460af2178c5e705e21e52236c691083a050423647998bce41146a0479786aa32023cac69d05ba10640cc855a8623052c6be8310821307042978cb3021235b20f6c3b903d91e4616c8b608b8b17141c9478b88ce11a430c4789850634f235cc7810d721d4430387858bea17c452c47819eb620dc518477f950e14ec541454186a2) (ReplayFast.packedGroup 6 0x4c064431189560c262ac8cd08193032468a82d8826f056409b42f386120bcc69a4309836206d46b841e581c2037461e40c98a020b6406481c10a86123c1648bb90c2e0b320d4c1a906763b72064c2d91a2a140416c82c9059a10241ad80c91b5613dc1de86030e8e1d1435a81a306120b442d789a90afe16b40f2873a861316b44ed88a70b0627f20d1c5a70e29032616482cd06e21e7406481a30611032629780c91e8613f216cc2d900750bd62be865085b3004c2d382f505b20e24304874705b2059c17a86b307320c4444a8ebe87331c1435990fd069e0bd44a189671eb607a42c582bd1d3a0c144b742d982ce16bc48a8995131e0b642fa8cd911390c461a7875f017e291a136c5a71329094602b8fdd0271087e6d28d3883cf14e41ad83ba83ab004c0f3806f140201bc0f3895b14ee1b3c470406f8026079c2d48a9100de1b2c588897d05a617cc767811f120101be00981d50076180410f84a90bd621e403789a6843f079c10f86ca83cf004c12883110bd616b40f381d50b4e269c42885ff04da2bb4254806f807e1964037426d8732396a128c3110b5a079c2d3816712ba29e42ff825111c60c8c1364311802616b418886b10b4e1d7c57443118b4e2572162c12705de162c26042518bd612ac2ee831083cf075401d41e5934a12844d141d583aa128c4d380131a8a079436582c5062a191412881e7084613fa251c9a70d320bd600986090e8e1acc2d685a705e911b62d785ad1309112628b86b6877b13dc2f141d58592269c87e834f0f1a3ecc3c3806d079a07542f085c10f3e00c464283bc83ab43f43c181d5091a170c30f85711a5d03262de8617019219842d19078874707542e4848d0cc10c66296831883cb07941d1430b8a4a0c2a211c5eb17fd0f663078e188673022c2a64337974a1862184c79d03820d44201849506110c063ce852f07b2034a162c30115ce2f24162430192022f24582421f86721dba098c4ab060204c419b421d843a087a1d9c2a707250b9617283b2878b022c047851c877f0d4465d42298b0a08a21ccc7510da61d3c3918af509462a7a1c6c4a10c550d4e30085230e620c72037c14b00dd0cee383810883530704297835103510cde18083a0865f0cbc0ab832c8663155c3e94109838214bc084865e863b148c1cc4309891a1712180c1d708d90bfe4308cf685eb059c4ae8a430eda238a16ec5230a350a7e7c2816c848b147c4de42218ada15541b9861c840f055c19b41fb91ee101c47241f988d2119c30f41a38c2a185c122416d9d1240ca0a5d0ed053d042e68483348027004c2c7810a8027042c2f6801303f60d4c63e82bf017e09f41c6863d080104ee0608e7882630c246aa87168217042c1038221026101ae199806a826f11bc30c40e3896a038a085c1370026042c117823305ea01f40d1827c8217004c09b82f5046608bc2f6814b0bfa04ec318810a829713f400981370277133403e4137845e004c1a98c7d05ba0bfa09acda51f0a161a009c01302d1027604e88d28263004c57b409d91920d7445d401380260884180402981663392009c30105b60cec4d3801302620274014802b0b0e18ca04ec531026a180416d85ed0d46196426d8761017e1f6c06986350916111c82b8f0d013a0f2401981f902d904c61808013134e0cec280814b0f5e14b424782db004217b409883bf02760cc422484228263180416d85ed0262215c18e41318bda42243b081f88027269c180833b09fa14c409a82db0bda17fc30883c50422004c10d9088802717b409b813100250f162ff84ed1d520f12224c6ed0b0e1f62009c60f0026161c01985e90992330a009c3c907661124009905689bb19dc0b8433b80420cec01d44db8a4a0d8a1dec69b179e0ff41de444d95c62b2c2038ada86db0db40ae8ba8877f133c26d42078042081c01d8353077d0c265f08d470d3d0bee5fd82fb1b89081e0108207061110862d38b2e877f309c1df433f9c1609d2199c333067e2c1a1dfc03b18510d363c78778867f0efc1e18af886670f041e18aea861300ec0b44301804200ea17dc3f91b8d081e0fd820681db03b413e42f989ba2fea179c1b91b450a364dc85af164101862d3890280430cfc5288021069a0c02010c0610042018419f855b051a43f42a0428d8a020d3405f89a6825f04bc6b3421f96020efc579421d87820f0c572406180c20cfc2ad834d043a34cc30082db09ee0be410d8332843b0b241a68061067e0e5c0e1821d060a156a10ec34d1bdd018628080610a62422a0ffc0c1038d0186164850100c20024266844c80c3140403084cb211501d61fd8d6a80c3156c28084a9069a0cfc1c785ed0bfa01840f1824680c3156c19f834d0ed614041cb85cf1a7e17f410f84a9038e03047478f1109720ddc2f6823900da07fc74482fb083e1064271902b05e60c24030821d1bfd018624d8061051a43541418d9900e90c261848060843f3be410f441f883e00bc21046ad805e0f4a180cdf106011a462998535079917162e185c48bcf179c60b455b89fe13f41a68786843b37ec700821d182d0bee2ad82fa889314c422445e79bfa0fec70043019e7e0c022f0c1c30b3d137626e8dca8ba3378c64c825b1be501d606e82b10d5a01d209dc02f003e04ea2e7c0c5038d126e01b80350001117e22f838e8833126c2e790f51879)) (q (ReplayFast.packedGroup 6 0x5742408dfb1aa61bf41cd81571e56134c1f1428f96f603546d78093017509a605d8f0c84af024c6d780d5038d065e273832f1fb5041e60b808316f6347c1c58df91bea0a147644093800e36bc026c19d033e024a020c0071f66001c23b8daf01aa2dec60b8041009a33c416581971dbe041c21c80ba820f0b2c39a8442809b305c0208dfb07fa037c0ae8d5309d6055c6a8802f1b2e3fd41f68bf11c0637fc7028507084e09c437d8f808083005c678815d0082354a00bc3a50905001e00b8dfb000e354c6d780d516f6033460b815d19e2013481c81c4809b03546d780171bf6013400381071aa6033460b815d19e2433c2678257028e0a4a12bc04d1b5e001c6a98b7b01aa005c6fd8107019a305c0ae8cf1219e1f5c0e341079aa603545bd8ca1002617fc32980cd09660cec60b409396f61842003c0171bf611dc00380090bce01b2004cf3d1b5d001e0048a3f19e232646a88d970302055c07c80171bf640fc1f68e03000e37fa004c4eb193236bc0048ef919e200f48248d97030201340aa802704d2006c26980db08ee03546fe8065012637fc6c88e790bcd024e6d78ef919e200f48248d970302055407c802d01aa041c6fc81b30e7237cc14a8092820f055401382990a2217f409b40099932005c6fd804d020e00240bf8cf1007a134c06d808108ee36bc06a80cd182e017c27584e109ce37f42f38e030afe36446ff808f074e0abc12b8df90d6206ec147805b0e4a17447b842578cea13dc12b842507990abe0bf8c9919e200f43008daf01aa2dec14a851321da11bc1578f430ce90abe6fc81bb012500266788daf01aa2dec78981c509ee00243fe822b076a0752144cc17006a0164269847707520eac1d383a50c7e37fc6fe85e70e4e3a5a083c0171bf6004c08384b2809b005c6fd8daf1e7a013212fc0db1c420252026c0171bf608e402d8c17009a004c64c8daf01aa0e0c678815d1aa601046fe845104ae109421482fd07a1095e01a8ea50c723ce406d80950e8205fc2af81c680830e94020404d88ee03540668c170bce08e41d28349099e33c40ae8d53008313ac1f840179932036c06a842d002e0fdc1fe8dfd182e08c473c82351bc6007c6fa825f0cba32143258e050d5e0a1c1574017993210b402083b908ee005c02682570512023c6ff8445073a0f1c00984bb004e00643fa813f024633c2144cc17085a036c6d78269201a0a2212bc017182e326436c840a809b005c60b8df519321c7421686470dfa159c32e86c904a6095c6f18e0509ae37ca00bcc990e12007c02680171bc511560ab8d52802f10b402080db046a37d432e86470c9a3cac36b86ff0d9238146428dfd08a2005c35084810976134c2af84fa84d311542298e050b3a380a094c0d5019a37ec6a884d30ae608c411a8dfd1f66378c6fa8c9904be04a2125c29504d2092a149c0130279024e040824b1b02094c702809305263cc2243c3ed1bfd102e32086808677057467842fd874e37fa06ac6ed0e2e32643748e01067637f42288c1701aa109417e871719321ba470084291bfe10b46a38dfa8677429c17ec6e91c02031c0628e0308a636bc07584b9182e326417e80d58d721ba470080d5201a1a0217ec48705fa37f406280c70dd238046d784b91932109421488831bfd0bf606280c71c0636bc25c8c9905fa37fc38a80c5018e36bc25c8c9901e237d438380c5018e36bc25c8c9901d6305c35c833b0acd0bf63748e011b5e03c46fa80c5018e12e464c80eb182e114c35c839f08521cbc17e86470c863cac36a8d210a76102a397c0c50e0d121e7018717090e326238ac6e91c02031c212842d15f637ea243c7150dd2380422986b9090e1bf438ec63b0d011c660bc8d968e2f03946d744878d721ba470080d5090d1c1e129825f04ae378c8348df28d731c1c06386b90dd238041fe87158dda305a384ce7b1b5d1c1e37485e70ddb03ac6d746e981e636ba367c4e71aa51ae67378dfa8d6f3c0c1c74593835a08ec429435f86be164c3e641198d060cac151900f0231104e30784130e66083a358c54b1d351ab601d8ac314c20d7454b4689893a049c3f346878d0e1a2475686d104c20bba34fc33d213510862108b2a8a5b1fc41cc87fc882b153c29685d90c1a175c28d80690c3a0a9c20a855501461dcc60a80f104f11a6e00981668967133c25944c5915616b4453436d898a0f4a014c36d00030004014465f803a35e2042c08520151926019854b188d0986130837e858b1c1435982c48277006409d45d586260d0224dc49b00ed04562f48e89022a1752322c0e5174518f61418d2480a7014c2b58cbb0e9118c622784270e850f9e1fb83e685bb15bc0ba82dc8bc7006c35645e1818a402226dc4db07e117165f48da107f636722c7ccad17620fec658458b80be019461c458585c63ac2197c5ff06de0cba1eec3dd09fd15fe6fe845d1c05156e73c80cd0c9115361a783870a831d8c24942218442305228fc2011a722f52059c48b0f421112000c0010166097c67e44ed89c23fe226dc1d7075d133648b811f113d13260b58a1c8047008c7548156898316cc2ca416f8916034c3d0816e896b43b419f43dd87fe0dbc1ee859e8947015c10044a1892a028420942218bfe088220ac52d19821054069408d811a1c221dec2751ed208e21ccc0c900750cee7b986808193) (ReplayFast.packedGroup 6 0x14e6fe8daf00b237fc00386c500a6140c21e86a519321bc431d869480f7005c6788c17006e01346a980fb00b237fc6fe84571b5e001c6fd87c7015e053c70184d300fe380436285030d4a1bc431d807a80ff01646ff80070f66037c32086ff1a75014e6d780d50349013600b8cf11aa603ec02c8dff1bfa115c6d7800716f610940838e01009a37ec2158c99011201fc60b87c7015e380c233857108f2053c269855d00a60ada0a7c0451ffa02d637086e51d16190405a8c9e80ff01fc6d7404d9aa6041c70084251bfa36bc0ac8c99009a053a0d2c5711905013606b801719e203ec02c8dff08ae36bc043800701aa15e4641804d1c0606e406d86de82b3354c0838e011b5e2dec8188656820f109402c8dff1b5e10a42138c991bf601542dc837d02fe067c6cb810701be053e79e8c16820f06c423b801719e201646ff8dfd08ae01946d78087000e3cf460b85e7006e01dc08383650c6d04ae7f480ad0ad631da06dc5c70b820d22047c5c71be90216275830e80b336bc02c8c99010a118c21a84de810b3804095825f000e053c6fd80db182e1ecc32086ff0c76037c02f812b00b2326406a81a51aa6055c6a8815b0036365c0418085036a06cc7018df906e60562042c451029e37ec04780d51e5a09fc069846f1c0a02141438df307ce37d421290d8834b114409580f9000e053c6fd80db182e1ecc31b86630c76037c02f80d503ea380c2b784f102b2365c13f808303623cb207cc01719e203e407d84548257053c6fd8007025618dc3d980db182d04ae269814f1bf61b6c33186a11bfa138c0be8e0281b7016405ecfb3193101660a78dfb002e04ac26980bd00b237f40d28e010012036c21686a108a20fdc0bf8f2b0dfa13bc73e41a588c615e40d284de80b304ac2718e0304ae036c02c8e0084af035409584eb1aa6138c701846b09a6005c678827102fe060432a8d971c02114c08040bd8256134c0488081002e33c400380d5182e035c12b81811b2e02f423583ad09c613ac1518e031aa609fc07d81b90dbe11846428e04817b305c269814f1bf6005c67880071bfa1f1c24d86370db6198c7fe80bd0afe327c3674257982e035c00b8cf1029e37ec0228007001215e413887c704ae0aba138c0090256005c678814f1bf601142dd84e3084a380c04a904f02f904ae00b8cf10256365c0c08173801215e427f412b8102005c67880071aa2354c07d81731c0606e409585a104fe0fb46fe857f09aa1b7c06b80d9182e08d46fa412b9aa2354c0b98e03002e33c407d814f1bf6001c700812b04bf0fb46fe412b87ee1144057c1f509aa19b43728ffc80b314e402c8daf0b4216ec21a8c9901b237d415c8f2280b30eb402c404f9bbe01da004ce01002e33c401e80d5015e00240278dfd025603346fd412b88a2097a027c0db002e33c401e800709c613ac7018d5302fa03ec3328f391de218bc04a812b1bf6109425d804f1fc900260578e0101b6005c678803d01220a246fe83ed1bfe10a422780950c86193436a86ff090a00241f68dff1c02001c6fd844504e2429c701853b11b90a26700801719e200f422882891bf6097e21683f704bd0a2600480af9c02005c678803d000e305c057842f055d02be7008007182e16dc6fd80db0bce02bc21f8dff1c0642ec3238667188a05f600b8cf1000e134c27587bb1aa5053e057814f1c02118c21884df1b5d053e036847701aa03342f340af9b52380c057888307da134c2358431086e380464c80db08a604042758d528203020400b8cf1000e035407d81b90dbe09fc15140af9b520e9c02cc46b21c60fb2026c0d51fd2320c66340358f663e0c3184017806a013400b8dfa809b01340be82fc806b0354026874b182e157c6fe80af1c02179c22880df00b237ec2678035084a120415586fc806b01646fd80df006a01342af800701aa414c1e78c99074e1a546ff864108523cda057c2cb0099016601a804d0abe001c14a87b31f061d0a01acb7b009a00d464c80d500a2016401a8c99009a06845bd8e5c80b304b405740359b5e0e0c60b8035067637ec02c817f009a001c0c681c11b2e04046a98ef9147e15e47008289029e0abc21290a0829f13ac2f341018af204040d88c1701ae017c04080071c020e2c3318365029e114422784d3090e37f21c5ce01182e00d406b80070c8618dc85d80950d2a37fc21285e7074e42841f643658362001c33186770e4a3c1c85c827f06ca0c0c1ba8df887070cec0048dfa869338141438df4867701340bf800701aa1d2c60b85b705fb3804165c5791b5d0abe34a80d720210aae60b80071f550a5606a8425085a0aac64c404d809a140212bc0d5084a10ac2f086231bfd01360268e01099e37ec0bec06d01aa0ff43a58c16809b035402684970cb213fa026c0d51b5e340405f40079b5e03540038e010af2071c6d78b7b207236bc0038e010af22dec7918351052a013443d8f10809b0d4412b8c1719e205746a9804d000e3804065846708c60a64607869102fa06b214cc3dd02b50a566d780071c020a3e2bc809284af001c70080b19b5e03547db868f0af21954049c6290a0101366d7804d000e3804020cdaf01aa1952003c007012636bc06a8575038d001e12b855f012601046fe8451000e11dc6d780d516f609a460b85e701be0a3c76f80b1178633c4212801b00aa)))) (q (q (ReplayFast.packedGroup 6 0x363d4854f0a46003402c81bf031a350428e85df001204dc00b40598a9e00340a08335052500363d4800d0bfe016400b879906a613f4255868b1d520b7202cc00d0986153c029852308de1a0c28e85190322176465d400d80a6148c006805900d2177c2eb8d41062e2ccc0e24059801a014c7e1400d8026014c01d87a90a9e148c30e861f202a00342ef85d70b7a16fc28c8d410546168424f83ed02ca03ac0728773068218441ac8277024a01b40f48d1300f6169c512811f12050036078854f0a46187430f85df0536146423787a90a9e0a8c00681611a81014e3d4854f00b2014c2d181c319a6034a029c053092a3052029c0b50026014c0988059015e198405840b58a9e150a058d01509f9014e60a854f01620b3430e861f053603d402940b181621ea41b8835100b2153c31680af0cc200843378d15182a213458140b18a9e19a482084fc80b302bc2a7852301a2031c0588c1508c6122423480590a1502c606380d10a9e148c0e0850b08de04dc30f85d71a3d02be2a787d30f52148c20480af002604c403340af8a461054748406f884a01ba054c5a7118d02662d785a7113902562d688de811f17ec344408795c60f7c58a4085930625d4203895e80ff07ec484407b8076059c3568f47152d01de20c85b080cb163c2e281811a25016630c81a900a7177c180404f89222f42026c1550222038a024c5eb1cb90106351848b0b9100f61018166806f12740f640358a6a0d5c05485930539009e018801f0401005e24f80098a9e01a4153861c800f002460b802700b237fc043801719e2001c01a8dfb007a134c0208e0308b200dc1fe8e0109d6354c07d81b901b6171c36f80dd1be900de0208e03007a005c6788009182e00dc0138007082205f2020c03d09c6009a01ec02707e600d46fd8009182e009c2328e0107fa01b201ac027006a134c6224035802e33c40048c17006e009c00380351c02037c01e843f1c063bd40be403d988a009a01ac02701aa00d41658fe8806b009c2128035010a354a01acb7b01aa009c01a8c9908ca01646ff81531c0a116c0048c171b5e00f4701857100fd00f60048c1701ae005c6788037000e06e40808c9f1b2e19940c08dd4806b10f402a812a801302c46d78059002e33c400380d51e7a39ec7d9801b193219c422280130012229c0bf8181024e365c46d8177028a156a013cdaf002e00d402080271f6e0a3a013c041006a05fc6d7803d002e33c406a8b7b182e00dc01387c70af23c8c2e08d0106ee38140248fed19320134212843b012a065c0d68d1f0c86380c8248df90d860c0c1b4404d9b5e00d40208c17004e1f1c7918d150799012606e808e804f005c6788037004e01646ff8dfd000e3782020c0271bfa01646ff801719e2001c70080411a421b943208049182e00dc1bc4049806a05fc00480bc808300d46d7817f001232640ce819f031e179c3498e7a806b009c6fe8daf00b237fc00b8cf1000e010470080351cfa305c2f3803701be013a01ac0411c0236bc01e8059002e33c406a8b7b0abe00d40248c99001206040948d9680930124134844105bd00d60208e0100b237fc6fe8457182e179c6d780591bfe005c6788007006e037c01a80771bf6190437f8481084a10a42dc8c98804f01342698daf007a005c06a8157004e044c0888299023101362698daf007a01646ff801719e2001c0bf804d182e00dc07c8d5102b6365c029856f0af2380c70085e7036a141c06f8cb480a736bc06a832f03990136269803d01aa353c0ab403d9bfa36bc06a8d5300a600f426984d51c063ef40bf8fb31b5e05cc64c403d80a6013400b8cf11aa603ec02c8dff1bfa0e7c22b80651b5e021c03d86650dde3ce4352840d0a0602bc70185071b2e02d40bf818f193200f404a80d9013218946fa8253039e08f45fa8df2816b36bc757817a815f37f402c8dff073e115c6a9804d015e0fac03d86650dde10342c086a50a0619ac3638f390cf2035408381051be6045c05a86171bf21c641bb85b300b237fc28483670bf20c1c380411782fe053c08b8d96829f05fc6d7801719e2022c0c7859d193237d401e80d90129045e06a81051be6005c67880fb2002185c6fc41079bfa01646ff839f08ae013403d86650dde10342cd8e04816b36bc06a896280f701646ff8dfd1aa601341cf845700a6005c67880fb00ca36bc043800701aa2dec0a881f50b4a37441818e031b2e37e41188de3008601ec20686f10c4e073c0e98df32146145c1248387070215640bc903104f901ee06a808b089601645bd807a815f005c67880fb00b237fc1cf8457000e03545bd86dd0dc21bbc745840d03ea16946e88e031b2e37e4045844b00f71df408b86150295014e6a98dfd00b237fc00b8cf1000e305c01b805300f602d4690407b80a601ec00b8cf1182e00dc0268d5301f601646ff8dfd073e115c0328daf010e001c2f385790b82381403f8e03037207d47f786650cda073c37786e5081a0fac3be85b50dbe037406b8df50496326203fc01719e203ec6d780591bfe021c00380d516f6069421e843b0c22036c64c80d70dbe09940db8d971bf2064468f81ca80a701ec60b804d1aa601646ff8dfd08ae36bc26984d51c06014c2f383df0d8a140c2e080db0d4a38147c686f480a7005c678803700b237fc6fe8457000e014c70080df2169) (q (ReplayFast.packedGroup 6 0x8e1648f571c1e0d4432f84a30472085406882a50b9e3e447ae84de803b0b2400e836f1eae383c3eb83d90cbe075c1eb84a30472084c01183dd0c0231fc27b863309663a3c0f083ef09ea11e405d402380321c0a00ec5eb027a32dc280401b80020b241458eef21360e541a8801b0cbe0f641eb84a30472091c193831f098d006e652801b064a0c8419482390046009c270816c803701340ad4001859208c47d9878d003600741458eef21e20e541a8835b1dce01140ea8053009636dc6478001193605944cb84cd1c55012e1eb868f009635cc30985c8808b0d4402283d70e96012c6b98613032501167d980451f6e083c1b1807f801213fa022cfb3008900767d980eb1e7e033400e80458f5621ba00ec2311f661e340758e79003a093c0668f3f00da0b2402281d500a600044c589ab138613341e08d1080031f04000811f1915014e4c18917047e2512022cf3f00a5006e1188fb30276031c066874b00fe014c0638e79003603447d9813b059202cc73e8175091a1e6c0558671008901fe063878d05920e542de8305074613fa029ccb7012501160ea80c0807f00cc022803b007e02fc02981d50bd612a415d807f042e1914117909a80ff17f40a540538066011433d803a808b36ac25485fd008a014c2f5814b007e02fc03f809b0576124a03fc4a9057609dc6bd8bd680a7014c01f80bf0bfa12a42f5814b045e0cfa029c03f008a02fc2fe84a90bd6052c028c2c30a82426a022c03f008a31540bc404589ee072401980d50bfa004c2548d3f1b16014c0288cd70332107c0228dc9010a047c06140538bfa004c2f580530bca35cc00984f7006603540298d3f0392362c66b807f1f66029c061811f013a02b2061c4c913cd02b6019803f0bd6370c18b90050159029e06a8897194a04440aa407f859e323c495893312a225141ae82e91b8607a4186827a80a717ac25488651a7e13dc01985fd002600fc80281c901aa00fc20f8dc9089a021409a83d700a6323c81580e4808b03540e4803b00fe3722019c5eb004214cc01f86108043029c0198601095217ac010863302da0a7c1d884f701ea004c1eb82310392094c10d822b000e0bec6e28bfb19ae36ec02287888043008405380330c0212a42f58633053e0f5c053803f10be1a7c19e82bb0c8a1ada053c03f0c0212a42f582bf029609d202bc6010bd604d431940538b0e05b400e84b48067029c27b80f905c60b8416d803f0952014c07d803300ae36241d084eb018607f40ea82b501c63ecc04d8fe905f1030e170803f018608ac118821b194a0cb43df830d04f21d2417c40c381da0ad407383bc80af046c16d82e105c6029c0298033059e030a019c5311986015c42f803302720eb45f340fb814e0b8c17082db0c0212a42f5822f01f6015c42f84a5027103ee119822f00a613dc170803f024209d47f48400818728e430487470d660bac43940538186014c07ac233045e1804254803f0bd609d43518bf68187029c07c82e305c20b6c2f285311986015c42f803302720edc1a3841701e9014e05384f705c60b8416d85e50c0200fc25485eb057e03ec7d983bd1f6600fc23d81f7076e030c2f0805281f70afc15a827904622fdc2f080c38832030a053c5eb007e21aa02bc03f0952029c0cc8057056903e601f85eb213203e46d581c881f300fc05f833d1b56173c2ed854d1c1d0146028803f04b103d61718edc81db3ecc0768e78818303044af40e59f660bea071cadb0f7e27ec539832312ad037e3fe8cd681b70b1c37140d987a6015413e406380c6358a060c8e5140a2bc41918a7a80fb36ac1a781c9001236ac06c807d069e072434185791f92104c117803f07ea37c42bc81fd07a202ee20c806c80fb0d3c6d581c90ade02ec06c8fc90af237c434190510c1e01f40eb83af005e05ec2568edb07760d3c01d80d501bd02ee1a78dab039203646f8856f0af23f2419586830c1e01f42f5835b029a184c05d8375001205e4060905101b607dc0eb84ad075e3b6c0368f850626037c03288130ef5036e2f584af0b0903666d5834f06561a0c0e480d901b615bc19a40db9b560d3c0e480db01c6104c07240f184661062072c1d51471038e6d5834f1ef9037e6d5834f0826049406f84cf00ca049206fc44d14e62ebc56d40db9b560d3c7f540d9854634a4078875281af2f1c74040d580260d0205ec5b30fa102d632c86a301a502a605488c281630ea41b640af8a4e0c4203dc527061100e601c8f1e80d30f14114406786ae0f5202cc127093a05ac25e8d0d1c55014e0748622806f03f401240178e0a1af401b400d83d20752004c01300d2003460a8059002e014c3d4854f00ce17fc08e8221016e00242ee80d301de01ec27e85eb09560cd433483a10d1604542ea867c80f7003460a87a90bfe002411085dd023a153c02c80170a460d8c18e862d0c1a13b2033c00d182a005c2a7852300ce19a46ae83a080d3148c2a780690bbe1464261800d182a016400b80670a86158202cc54f0a46118c234841a802f00342a78543002e148c2a7810d001a305403d806908d201641b0407b982a153c29185df0a32004c0eb8b0280b300342a780090671005e29180170bbe35040ca87a6802f003460a85230a9e0434004806908d2005c19c8d40802f176400b81951975005e0068c1500d211a42a7854306c1) (ReplayFast.packedGroup 6 0xd440de8ea701421fec05c400b801600ac03180c9001a01ec0098017004a00c41b8878b006a06f486785c31a1e112201ac78b06e200f406980850d4d00c623b801303f2187429c855d007e43fc01a4025801a018c01580130bde180c3a2870d0d6a1d1c2fe8017001611dc064835100f600c40f482bb011a00941ad81f90dc6167c60840258112295447c80250b062c3a044c6bf18061dfc0448c511fe500c630187450e1a1d1c359803118061dfc7ad808993a6285c5088c0d098902161b8878b1e0231342e14017801611dc03180c9005600346d5807b0c121d1c3a787230ad22c5c00b8768806b1d9458b8af311f22c941378768801700d40068063001606f41a882bb071e1364042400b806a003415d800a806b00d4031800d037a02246f685c28113003401a81bd0196021201ac00d007a00d406380858b3e1e0a01ec3510116022488081aa806b00341a882b30b860e5c04f80f7045a1a9a015c00d06a201ec3ce81c1005600d420185530566196c1c94035801a00ac3ce807b0ada00d401e878b0b9900f6006852f06a21e9a015c00d00f600f40158109035203a42018617177100ae0e0852f0f3a0b340428553005500f600681c100f600f404d861f0aa6021204dc79d06e21554084840301421cfa01ec1c106a200f43ce85550806154c30b80db01a5018e304874f0e461f4c29c800d06de0d4434c833d040a051c2b1806281272f3406c403d85360eca006c07b0026003419e822f019207543c286030e8e1afc382809313a6285c492803d097e281c2f585311d2227844c3816b0f22059a049c0c90f0a180c3a386b303aa024c4618a310eda24fa049c6bf0d660324009807b1ec214b42f585311d22024c08f8912812722dc44888f5113605ac3c88900801b004c164807b000200f405480930c1211d41b783ff0d461d1c7ab83950b821acc25c8f5b041e0032049c013007a02a4169807b01921e1444888f502d6180c07e8f3b0e8e07a43f886850d7e07542f5834b0a623a4444d825b030d01ee03d855700fd02161a8800b072230841f4407b810a01ec3e980c90136028c0b2809d0f72024a051c09b010a01ec3e980c90146175c1df809c8147026c042807b0fa6032430e8619013a16f43dc852906b603242e181bd013e382408d8e2b146217d416886050e8e1acc20282ec813b07540f4886905e2296a03dc5271d220f1403d409b810a1f4c06480131002026c2938e9100f717642eb807b0a36187430c85c3058242ac1af877281371f4c06480130d9502164d387d300260214731807b0a520d443b88bab0ece1e9c37585cd023606f405081ae812714a428d83370a3a177c25b846f0c3a107475385c2810b269c04980850b66187c30c81930bbe01ec330409380261f4c19a8bab0ece244c17f89ac810b149c3e980c90026059482380850bfa1f3a042c7850c061d1c35f8bab0ece21a4168806d010a16ac12e834b152102164e089b108fa26fa03bcf5b05de069c2d48076810713cc2e4408181a20dc42df8c1080ef29d43af893680c71eb43ee4005800a018a01cc005007101d600284e8801f00140074003800a000a032c0050e350056002801480c300143104057800a3c82029c7470c11014627f80330a0101362a1844b1eb9012e093856505d9011600989fe806f26d42d58b1e806b03140638544806300dc3b2402b8c3e02dc2bd4029a04203bc793402780122c9a011c4950146035a00ec0611211006e08d8034803304f40e480de800b001400c8ed510ed00663a386bf0026006c35f85a70031006e2a387fe8033059c28a882c800b21f42d388848003000400d801d000a006465b850106a23d5c65b82c90a6636ac27f80bf0c9e087c33e805680330014000801b004e006427f81ff0952007401184d10c1e0812011c01d00461d840ba85cf0066093425486011d1e0b242658e6f038e12e4079802903321a742238d1f0d62040c3244029843e0c2c0ea80e300ca014a00cc0270002006c002802309ee14ac2bc83dd09b63a4400c802b0f5e0f4403b40278002006c00e800500460b2410c8d0500522f1406e805f0a020c0c1bb85750af215bc27e8e911a2e3464269876102ea332c0138cbd09d6344c0ef4029978a037402f850106060ddc2ba85790ade13f47488d171a32134c3b081751996089c013c08308a606e443182a10cce346c14b8e5f19fd008e306836f1ead0016000801b003a008c00285eb0a5a2d62002c02300da37b4000801b003a0b241bb80050386009c02285750af215bc0f28e9102923314229802909ee136c20c80cf0b1e0204018827f05621abc42d807517b500c6164816f1b4a087c6e940298a5a1f5468983cd1cde11cc7ae4027809a0a62002c0230036173c7478001003a0b241bb850109fe12a4013860f069e0e04268824d068639bc2c5804b047208540168031039e00146d281e302ea04bc014842509ca0bcc7a78cc5008a0a1415686ab0d523cd479c80511846090c5f4405181ba159c8708cae809712a4268851f03ba076c21140459a0a35840ae8c2a804f13fc28084a91d1e01b416480bf09be17f401f8045004e087c1f78418808b08e40f1845e8047000400d801d059232dc1a88501012602fc6d58da5043e117a00ec01d00460e040228cb7033609ac68f8022808b0b2432f813d08be3efc05f80510945))) (q (q (ReplayFast.packedGroup 6 0x5c06280d1045e0c6a00bc01700120c5427c401790fe3c0400b897f05860d3c13c80910d3229745498013144a00140b581891205005e161802a800721fc2fe8659060a03140018a930096005c57b803d1e02019a025c013144a25fc001800510fe0c14169816b00aa15442d589c3069e00fc01c8b070a6e012c0f482bc80ab004c51282d3000600143e990ef14ba10841ad85f90b0233bc2d586c113861cb401f849d160d000e32c85fd0026007c258855706620154290800321c5007e00f806a80eb098c343818a804f240c4bf802715260c8c00240278abe009a02fc05f185101ce01f816880d3292c034401b9eb63d840f4801a8007000c172406f8006052a035c0031975019600184a480bf000c096405580061faa022c0030fb500ee00182728073000c748403780063a22014c0030bd1007e1ab8168802b000c308400f944a2974589847112fd001637b80050046003c6d58036801f1bdc00280231b5626da003c4a7002900160028007003900160118005001e001c04a40058006003c2d780050a56001c44c80290c21003e47a800780da001c590820d001e001400f802f8f0e00a603e8318801f0a34003c00f0052047c002855f041600bc00387cb041220ec303879519b633640f482850e8e1d3c16a82d700de1a14339815f05ee06dc0c1817106d619fa003c007155d00be002855f0416003c014811f0c123cec3a3874f0d0a1acc2d786e70ce637dc0f481ef00de058c0af80730316061404b81b109ba190a014c01f002600142af800713d62874105883b055213dc5078a17008a004c0028f5d0b660bd450c401f8026007c0118a1c803f008c590800f00462bfc39b8a88801f003c4b5897512e600144b885af0b5a0bd448880bd12b1003e00784f70009003e4ba80131242003c2e58960800b00140038ab30b4e2aba002c6f30dee001430487510da61d3c391856303ce0dea002c007000a0b64526400f823e048c4b0400780161bda002c3030075000e0028003001e08c411b8deb044a2e3c00384eb003e16445c5400f801e001404080890b91003e00785eb09c613f2007c003001e37ac0148266803f000c0408fb316ee2e0400381d116a5003e00280810b91001600282370005001613585c10006182c0028b8b190a429c00f8e7b0af50016001806d171a0fdc5c48f3d16d5000e00280030bd6003c5a3806d005e2d141fb8039169500be00280030bd6178c0178f79166900be2f583cd000a020459f805f087a015471285c916960f4c0468dd9005e2ce45a4844f01022cfc001806505222cf475986170d5e01d45a140658006020430682bd020a09d202fc0050bd60f342128081167e2cc402f8b4f050e14346ec8b3880bf2cc42f583cd084a020459f860b0c1a170422383a7179a024c59c850d05060a0459d81f116790016002800f800617ac00784e30ada13e2007c003010201e42e4400580da000c29c85eb000a003c1fe83f906662e6c2b690ff0439003e03685eb079a000c01c806a800b001400740398ada1402007c5eb0a02000c2b78b6e800b01b400183fb04d6123c2b78b70800717ac002800300f60f32002c003001e2ef402f806d000a02042f585ed00ca0fe4135848d16de2da404280dd0b822d7c5ba81b9050e11841178b67007205741f7884d16a901ee247850080cb2ef45b6405f80062ef45b9400f800617ac8018b6a800b000c2f585010af22cda001c00f1682003c6f58003166a13ac5a38b4b000a2d141fb806c800b003c0018b3516962d34229808d0bd614041e685e30abe10947a984851f722d0c37c8b3b03760012007cdeb000602042e485eb00be3794045806500da0fec1fe808f079a178c0a9842500f62e745c285011ea6114c2af8b91001e1212032c4eb173601b45cf845d171a02045c38de50bd60fe45cb85e31f723d4c0aa8b7f17260c0c03286970c7a08bc5bc408f89d601aa045cb6504ce01b40a983fd16c5003e37c8285001d000e0018dea80d72e545cb83fb1689000e2f5860b0102050c13390950b92054c2218003004601aa017c28301162cea001c0810b92050c1338c85003e00bc0a984d3172e2d145c18b9908a606e4047800316fa088c5c4408f8bd617b40ae813f16b502360408de501c22cfa045c223168102262f5850109fa15b413340858bd613ac27e4081846a08cc30585eb1682171c5c6806d07fa0fec5c48b8b079a42546de844680f72e341fd8b8a80ef169c34d406380c601b41e1801302ce008c4c1810f152d0146028806380462c22028c01302ce008c0068b291586260c16285048047008c018403d89e600ae1ab8c4f0ba5008e0098023175626b45e480990e15008e0288023006200ac351800d203a0024009835708f61512015c02b0f5e0d32015c6a3001a4074011857701a6269c012c0090941008e01189ad0046244c00980230ebe2eaa011c01300461ebc012402380621a8c006901d0012004c0698023004b21cc0ea81e90c121d1c3598076801b17fc01884210056009400485fd15fa00f42f785d700c6003403d8e5d024a049c04087e70345020652e8b13011e2c8203dc5ff006205a2006c0310019018e2ff8031147100f641580358bfe00c6005803a805715f42c08b2c804b17f427c400d80261d6a005c00b134e01ec006802b0016005c03187710102122c2cf8bb8802f) (ReplayFast.packedGroup 5 0x1d1c35f806d0026261c3ef8999137626fc4c985f105a621742b4837f048214f429f8016801f011c01a8023004a00441e586090e8e1afc2998013000212ac19a806902ca00dc03286bb006a008c01284ab0a6600441e58069006e0194000800f004a008c255803500220f2c2998069006e019419a81650c121d1c35f801317560f84677401180460094008885f023600fc00080190f4a003a008c4ff00460094018806d0a66009c24787ab1b0a012402780a51f6606840ce83ed002203c46c4804d005a084417085df040d009e3d78024803b000430487470d66004c00e4025804636ac4d3401f80020e1200ec00f1eb62eaa00cc0131755003e2cb8a90800f1ebc00f40018b5a00040038776800301dc1698007004600043f081e91b560752003c06d00ee18243a386bf0d66000400385a7001e006c542803f04aa29fc1e1858c801f003c2d3800700ee0b9c1cc86090e8e1acc000894312de3d840198f66801f0e64000800f0066008a007c0770b4e001c30487470d662a143d88f60800f134c03f80770c121d1c3598745000a001c7ad80190b12003a00cc077073218243a386b3000e1afc000801b0e0a01b40028c1b003a006403b83990c121d1c3598f61023e00040198432803b0e6430487470d6601dc00386bf0002006c382806d000a306c00e86090e8e01dc00380050d663d8408f870500da306c3c9401d800200662d38967006625ba003c001073218243a68007006601b439585a7105e2a142f982bf152a01042be83df0981001e30487470e0a01b40028c1b0b4e29fa000c0070192169c2d78013067a000444e400f8be60e32003c013000e0d6401185ad017e003a00bc47f00ad001e3f485af04da0e644d3801f0b5e008c03684bb002618243a6872b0e8a014c35982450b4e1c445d587e50be215f41698f5b1ec207bc0f5862b0236126407f869d0266152c00b8503015e18d402085b30ca216541ed8006802f01b42ff800500ba26cc05a8659008a02843ab400f83aa07a430487470d6616bc4c8846c8007003c2ff801d0026289400b897f023e000c55f8019164e01c454940198026289400b8026801f00740098017001e000c06a801d0026289400b897f023e2afc012835b202a006403a803f138500960098a25002e25fc00e8a5d0eda1acc366800306f62afa00bc0171525007e2ff840f0d46407401280d2802f017c0098a2505a6007c002801d221e2c1c03984fe801b003402c400382d22cb434c8a5d0072004c5128a9305a6000c589806d0056005c6a2823b00de12642108581183a1c3c360853917f20d12015c00d0a4a14ac210800506aa2c9a00bc34f10fe)) (q (ReplayFast.packedGroup 4 0x4c0b3800713060034584400f800200bc51c400b80160004003898300060ddc2af8051152e2984356850f06f605940b586d1000a1c8c085400b8002004c0b380071306000c1bb855f00a200fc54b88870d46002c1ad83e5147205940b5848b000a02bc19a86170105002e00085ff0776186c21085390b66000458a85f70006158c3908729010e1522003c001000616bc4e381d9147100060118001001e07540058531000e004c1ac8014801f001c000800b0046004c38f8031000e00040098251001e004c0038d3905c2077402d80b109fe1804014400f8046219c4d38007804600c42ff8001001e075400f82bf0d46001c29587870076174c03e8495046203da007c023000200c4010802f09fd001e01180310002008427f400180620094003800f0b56009430487470d7e1acc00580130002006400889ef00362662008c01900da003c0008035004a008c00883c9079600c4304874d0e561d1c35f86b30606004c00b87e3130e1f7c2a58f5b05a61e941208043137e17c42c0880b093203fc0148587039e07cc3468f0500c234941ed8598803300044c980179b56008a007c001164a182400785390e25003e0058001004618243a886d309fe00fc00e800f157a09844e0400f8b56000401184ff007e003c002800b0c121d44369874f0e46) (ReplayFast.packedGroup 1 0x285a70002000a002c00100060014561800700c600040b483891471001600080031782000454b800b1652003c0008009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26738 : (runProg 6 (evenMask 217) (s26738,get4 s26738 0) p26738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h79 h84 h93 h108 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4292 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u114 114),(R Z5367 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6787 u16 16),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z3060 121),(R Z7592 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4695 u115 115) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5549 u93 93) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6910,Z2052,Z2052⟩,Z3449⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4890 u76 76) u114 114) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,(R Z5768 u114 114),Z1340,Z1340⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z7109,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,Z3703⟩,⟨⟨Z657,(R (R Z5047 u115 115) u117 117),Z657,Z657⟩,⟨Z1635,(R Z6494 u28 28),Z1635,Z1635⟩,⟨(R u57 Z2518 57),Z7275,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4356 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1004 84),(R Z5399 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1922 u117 117),Z6818,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3317,(R Z7690 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z288,(R (R Z4785 u76 76) u93 93),Z288,Z288⟩,⟨(R u71 Z1171 71),Z5609,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z6973,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3519⟩,⟨⟨Z453,Z4944,Z453,Z453⟩,⟨Z1379,(R (R Z5826 u114 114) u124 124),Z1379,Z1379⟩,⟨(R Z2347 u125 125),Z7146,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3760⟩,⟨⟨Z695,(R (R Z5254 u100 100) u117 117),Z695,Z695⟩,⟨(R u1 Z1674 1),Z6713,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2726 54),(R Z7357 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4474 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R Z5458 u114 114),Z1038,Z1038⟩,⟨Z1968,(R Z6847 u28 28),Z1968,Z1968⟩,⟨Z3359,(R Z7754 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4819 u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R Z5643 u115 115) u117 117),Z1222,Z1222⟩,⟨(R (R Z2161 u46 46) u58 58),Z7046,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3593⟩,⟨⟨(R Z492 u76 76),(R (R Z4974 u93 93) u115 115),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5990 u28 28),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2412,(R (R Z7192 u16 16) u28 28),Z2412,Z2412⟩,Z3840⟩,⟨⟨Z800,(R (R Z5299 u114 114) u117 117),Z800,Z800⟩,⟨Z1724,Z6735,Z1724,Z1724⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7439 u16 16),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4602 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u54 Z1089 54),(R (R Z5504 u117 117) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1997 7),Z6888,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3417⟩,⟨⟨(R u7 Z344 7),(R (R Z4853 u76 76) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2219 108),(R Z7079 u16 16),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3647⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z5013,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1556,(R Z6194 u28 28),Z1556,Z1556⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7238 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u65 Z851 65),(R (R Z5334 u93 93) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1779,Z6757,Z1779,Z1779⟩,⟨(R u121 Z2957 121),(R Z7474 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4230 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4300 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R Z5377 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1882,Z6794,Z1882,Z1882⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7605,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4737 u76 76) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5564 u93 93) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6920,Z2058,Z2058⟩,Z3456⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4899 u76 76) u117 117) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R (R Z5784 u117 117) u124 124),Z1355,Z1355⟩,⟨Z2313,Z7120,Z2313,Z2313⟩,Z3713⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5204 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1644,(R Z6538 u28 28),Z1644,Z1644⟩,⟨(R u54 Z2567 54),(R Z7296 u16 16),(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4384 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),(R (R Z5413 u117 117) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1928,Z6824,Z1928,Z1928⟩,⟨Z3322,Z7713,Z3322,Z3322⟩⟩,⟨⟨Z293,(R Z4791 u76 76),Z293,Z293⟩,⟨Z1182,(R Z5615 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z6987,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3545⟩,⟨⟨Z461,(R Z4948 u117 117),Z461,Z461⟩,⟨Z1386,(R (R Z5848 u117 117) u124 124),Z1386,Z1386⟩,⟨(R u126 Z2384 126),Z7153,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3787⟩,⟨⟨Z701,(R Z5264 u117 117),Z701,Z701⟩,⟨(R u65 Z1694 65),Z6717,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7403 u16 16),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4494 u100 100) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u93 93),(R Z5476 u115 115),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1975 u118 118),Z6857,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3376,Z7798,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4824 u76 76) u93 93) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5659 u100 100) u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2171,Z7057,Z2171,Z2171⟩,Z3613⟩,⟨⟨Z500,Z4983,Z500,Z500⟩,⟨(R (R Z1471 u30 30) u61 61),Z6006,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),(R Z7199 u16 16),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3860⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5313 u93 93),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1743,Z6741,Z1743,Z1743⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z7447 u16 16) u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z4196⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z5517 u93 93) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z6892,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3427⟩,⟨⟨(R u71 Z364 71),(R (R Z4862 u76 76) u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5713 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z7088,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3656⟩,⟨⟨Z603,(R Z5019 u124 124),Z603,Z603⟩,⟨(R Z1578 u63 63),(R Z6306 u16 16),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z7249 u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,(R Z3974 u76 76)⟩,⟨⟨Z864,Z5342,Z864,Z864⟩,⟨Z1790,(R Z6769 u28 28),Z1790,Z1790⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7526 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4322 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R Z5384 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,Z6803,Z1897,Z1897⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7615,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4745 u76 76) u114 114),Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z6938 u16 16),Z2071,Z2071⟩,Z3491⟩,⟨⟨(R u65 Z427 65),Z4929,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R (R Z5803 u114 114) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7129 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3733⟩,⟨⟨Z681,(R Z5224 u93 93),Z681,Z681⟩,⟨(R Z1655 u128 128),Z6574,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2632,Z7308,Z2632,Z2632⟩,(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4413 u93 93) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5425 u93 93) u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1951,Z6834,Z1951,Z1951⟩,⟨Z3333,(R Z7741 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z297,(R (R Z4797 u76 76) u124 124),Z297,Z297⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5627 u115 115),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),(R Z6996 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3563⟩,⟨⟨Z476,(R Z4962 u117 117),Z476,Z476⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨(R u126 Z2391 126),(R Z7173 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3823⟩,⟨⟨(R u7 Z716 7),(R Z5279 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z6721 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7415 u16 16),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4065 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4540 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5484 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z6864,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3384⟩,⟨⟨(R u71 Z332 71),(R (R Z4834 u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R Z5670 u100 100) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z7069 u16 16),Z2187,Z2187⟩,Z3618⟩,⟨⟨Z517,(R Z4989 u124 124),Z517,Z517⟩,⟨(R u126 Z1542 126),Z6030,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2433 127),Z7210,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3864⟩,⟨⟨(R u1 Z814 1),Z5320,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6747,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u57 Z2946 57),(R Z7461 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4214⟩⟩,⟨⟨⟨Z156,(R Z4652 u114 114),Z156,Z156⟩,⟨Z1116,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z6896,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3434⟩,⟨⟨(R u71 Z368 71),(R (R Z4872 u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1317,(R Z5730 u124 124),Z1317,Z1317⟩,⟨Z2233,(R Z7097 u28 28),Z2233,Z2233⟩,Z3665⟩,⟨⟨Z625,(R Z5030 u114 114),Z625,Z625⟩,⟨(R u127 Z1588 127),(R Z6330 u16 16),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2489,(R Z7254 u28 28),Z2489,Z2489⟩,(R Z3984 u76 76)⟩,⟨⟨(R Z885 u20 20),(R Z5347 u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1815 u100 100) u115 115),Z6776,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u57 Z3020 57),Z7567,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4347 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z998 84),(R Z5392 u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1908,Z6810,Z1908,Z1908⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7645 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z272,(R Z4776 u76 76),Z272,Z272⟩,⟨(R u71 Z1163 71),(R (R Z5592 u100 100) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z6961 u28 28),Z2083,Z2083⟩,Z3503⟩,⟨⟨Z436,Z4937,Z436,Z436⟩,⟨Z1373,(R Z5818 u115 115),Z1373,Z1373⟩,⟨(R Z2342 u125 125),(R Z7134 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3756⟩,⟨⟨Z690,(R Z5241 u114 114),Z690,Z690⟩,⟨Z1659,Z6618,Z1659,Z1659⟩,⟨(R Z2637 u52 52),Z7332,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4030 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4422 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R Z5437 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1959,(R Z6841 u28 28),Z1959,Z1959⟩,⟨Z3352,(R Z7748 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4809 u76 76) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1217 120),(R Z5634 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),Z7040,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3570⟩,⟨⟨(R Z487 u76 76),(R Z4969 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1421,Z5974,Z1421,Z1421⟩,⟨Z2401,(R Z7188 u16 16),Z2401,Z2401⟩,Z3833⟩,⟨⟨(R u7 Z723 7),(R Z5290 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6731,Z1712,Z1712⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7427 u16 16),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4582 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1080 54),(R (R Z5494 u114 114) u115 115),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1992 7),Z6884,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3390⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R Z5683 u100 100) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u44 44),(R Z7074 u16 16),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3641⟩,⟨⟨(R Z543 u76 76),Z5004,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1547 u93 93),(R Z6130 u28 28),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u127 Z2441 127),Z7222,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5327 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,Z6753,Z1767,Z1767⟩,⟨(R u121 Z2952 121),(R Z7468 u16 16),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4224⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4680 u114 114) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u118 118),(R (R Z5538 u93 93) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2031,Z6903,Z2031,Z2031⟩,Z3443⟩,⟨⟨Z387,(R (R Z4883 u76 76) u114 114),Z387,Z387⟩,⟨Z1336,(R (R Z5741 u114 114) u124 124),Z1336,Z1336⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z7102,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3689⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5037 u115 115),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6382,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2498 108),Z7267,(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u84 Z892 84),(R (R Z5359 u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,(R Z6782 u16 16),Z1822,Z1822⟩,⟨(R u57 Z3033 57),(R Z7588 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4294 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z5369 u117 117),Z917,Z917⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6788 u16 16),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7594 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4714 u117 117) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5553 u93 93) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z6912,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3451⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4892 u76 76) u114 114) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R Z5770 u117 117),Z1341,Z1341⟩,⟨Z2295,Z7110,Z2295,Z2295⟩,Z3707⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5052 u117 117) u124 124),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1637,Z6502,Z1637,Z1637⟩,⟨(R u57 Z2521 57),(R Z7293 u16 16),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4364 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5404 u114 114) u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1923 u117 117),(R Z6819 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3318,(R Z7692 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z289,(R Z4786 u76 76),Z289,Z289⟩,⟨(R u71 Z1172 71),Z5610,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z6977,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3521⟩,⟨⟨Z456,Z4945,Z456,Z456⟩,⟨Z1381,(R (R Z5833 u117 117) u124 124),Z1381,Z1381⟩,⟨(R u126 Z2377 126),Z7147,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3762⟩,⟨⟨Z696,Z5259,Z696,Z696⟩,⟨(R u1 Z1675 1),Z6714,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u54 Z2729 54),(R Z7359 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R Z4043 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4478 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R Z5460 u117 117),Z1044,Z1044⟩,⟨(R Z1971 u118 118),Z6848,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3372,(R Z7760 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4820 u76 76) u93 93) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),(R (R Z5648 u117 117) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7048,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3606⟩,⟨⟨Z493,(R (R Z4975 u93 93) u117 117),Z493,Z493⟩,⟨Z1461,Z5994,Z1461,Z1461⟩,⟨Z2423,(R Z7194 u16 16),Z2423,Z2423⟩,Z3854⟩,⟨⟨Z804,(R (R Z5301 u114 114) u124 124),Z804,Z804⟩,⟨Z1726,Z6737,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7444 u16 16) u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4608 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u54 Z1092 54),(R Z5511 u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2007 71),Z6889,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3422⟩,⟨⟨(R u71 Z361 71),(R (R Z4855 u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2220 108),(R Z7081 u16 16),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3649⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z5015 u114 114),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1559,Z6202,Z1559,Z1559⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z7241,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3931⟩,⟨⟨(R u65 Z853 65),(R (R Z5335 u93 93) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,Z6759,Z1787,Z1787⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4232 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4306 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R Z5378 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z6795,Z1893,Z1893⟩,⟨(R u126 Z3205 126),Z7607,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4738 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5566 u93 93) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2059 120),Z6921,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3458⟩,⟨⟨(R u65 Z421 65),Z4922,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5791 u115 115),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z7121,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3715⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5206 u124 124),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1646,(R Z6542 u28 28),Z1646,Z1646⟩,⟨(R u54 Z2579 54),(R (R Z7297 u16 16) u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4017 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4399 u93 93) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5418 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1931,(R Z6829 u28 28),Z1931,Z1931⟩,⟨Z3323,Z7715,Z3323,Z3323⟩⟩,⟨⟨Z294,(R (R Z4793 u76 76) u114 114),Z294,Z294⟩,⟨(R Z1203 u20 20),(R Z5619 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),(R Z6993 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3546⟩,⟨⟨Z462,(R Z4950 u124 124),Z462,Z462⟩,⟨Z1387,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1387,Z1387⟩,⟨(R u126 Z2386 126),Z7155,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3789⟩,⟨⟨Z702,(R Z5266 u124 124),Z702,Z702⟩,⟨(R u65 Z1695 65),Z6718,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7404 u16 16),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4506 u100 100) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R Z5477 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1976 u118 118),Z6858,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3378,Z7800,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z326 71),(R Z4828 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5661 u100 100) u124 124),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2173 108),(R Z7058 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3614⟩,⟨⟨Z503,Z4984,Z503,Z503⟩,⟨(R (R Z1472 u30 30) u61 61),Z6010,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,Z7203,Z2428,Z2428⟩,Z3861⟩,⟨⟨(R Z808 u79 79),Z5314,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1756,Z6742,Z1756,Z1756⟩,⟨(R u57 Z2940 57),(R (R Z7448 u16 16) u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4198 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4642 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5519 u93 93) u124 124),Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6893,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3428⟩,⟨⟨(R u71 Z365 71),(R (R Z4863 u76 76) u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5715 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z7090,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3658⟩,⟨⟨Z609,Z5021,Z609,Z609⟩,⟨(R Z1579 u63 63),(R (R Z6310 u16 16) u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 Z2481 108),(R Z7250 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,(R Z3975 u76 76)⟩,⟨⟨Z873,Z5344,Z873,Z873⟩,⟨Z1791,Z6771,Z1791,Z1791⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7532,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4340,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z948 84),(R Z5386 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1898,Z6806,Z1898,Z1898⟩,⟨(R u127 Z3255 127),(R Z7633 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z268,(R (R Z4746 u76 76) u115 115),Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2072 120),(R Z6939 u16 16),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R Z4931 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,(R (R Z5805 u114 114) u124 124),Z1368,Z1368⟩,⟨Z2325,(R Z7130 u28 28),Z2325,Z2325⟩,Z3735⟩,⟨⟨Z682,(R (R Z5229 u93 93) u114 114),Z682,Z682⟩,⟨(R Z1656 u128 128),Z6582,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2633,Z7309,Z2633,Z2633⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4414 u93 93) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5426 u93 93) u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1952,Z6836,Z1952,Z1952⟩,⟨Z3337,(R Z7742 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4799 u76 76) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1210,(R Z5628 u117 117),Z1210,Z1210⟩,⟨(R u121 Z2123 121),Z7011,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3564⟩,⟨⟨Z484,(R Z4964 u124 124),Z484,Z484⟩,⟨Z1391,Z5958,Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z7176,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3824⟩,⟨⟨(R u7 Z719 7),(R Z5281 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6723,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z7416 u16 16),Z2825,Z2825⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4562,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5486 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z6866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3385⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4836 u76 76) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z5674 u100 100) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z7070 u16 16),Z2189,Z2189⟩,Z3619⟩,⟨⟨Z519,(R (R Z4996 u100 100) u114 114),Z519,Z519⟩,⟨(R u126 Z1544 126),(R Z6062 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2435 127),(R Z7217 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3866⟩,⟨⟨(R u1 Z817 1),(R Z5321 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6749 u16 16),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u57 Z2947 57),(R Z7463 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4216⟩⟩,⟨⟨⟨Z159,(R Z4654 u115 115),Z159,Z159⟩,⟨Z1119,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6898,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3437⟩,⟨⟨(R u71 Z369 71),(R Z4876 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1322,(R Z5732 u114 114),Z1322,Z1322⟩,⟨Z2234,Z7099,Z2234,Z2234⟩,Z3666⟩,⟨⟨Z632,(R Z5031 u115 115),Z632,Z632⟩,⟨(R u127 Z1597 127),(R Z6338 u16 16),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u108 Z2491 108),(R Z7256 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R Z3986 u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z5348 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z6779 u16 16),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u57 Z3021 57),(R Z7568 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4353 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5393 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1919,Z6811,Z1919,Z1919⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7646 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z285,(R (R Z4778 u76 76) u114 114),Z285,Z285⟩,⟨(R u71 Z1165 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6964,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3505⟩,⟨⟨Z440,(R Z4938 u93 93),Z440,Z440⟩,⟨Z1375,(R Z5819 u117 117),Z1375,Z1375⟩,⟨(R Z2344 u125 125),(R Z7136 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3757⟩,⟨⟨Z691,(R Z5243 u117 117),Z691,Z691⟩,⟨(R u1 Z1663 1),Z6634,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2722 54),Z7334,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5439 u117 117),Z1023,Z1023⟩,⟨Z1961,(R Z6842 u28 28),Z1961,Z1961⟩,⟨Z3353,(R Z7749 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4811 u76 76) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1219 84),(R (R Z5638 u114 114) u115 115),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2136,Z7041,Z2136,Z2136⟩,Z3572⟩,⟨⟨(R Z488 u76 76),(R Z4971 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1422 84),Z5978,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2402,(R Z7189 u16 16),Z2402,Z2402⟩,Z3835⟩,⟨⟨(R u7 Z725 7),(R Z5292 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1714,Z6732,Z1714,Z1714⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z7434 u16 16) u28 28),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4584 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5495 u114 114) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6885,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3412⟩,⟨⟨(R u7 Z338 7),(R Z4849 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1265 121),(R (R Z5685 u100 100) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),(R Z7075 u16 16),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3642⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5006 u114 114),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,⟨(R u127 Z2444 127),Z7227,(R u127 Z2444 127),(R u127 Z2444 127)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5329 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,(R Z6754 u28 28),Z1768,Z1768⟩,⟨(R u121 Z2953 121),(R Z7469 u16 16),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4226⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4686 u114 114) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1127 u118 118),(R (R Z5540 u93 93) u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2035,Z6905,Z2035,Z2035⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R (R Z4884 u76 76) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,(R (R Z5748 u117 117) u124 124),Z1337,Z1337⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7106,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3690⟩,⟨⟨(R Z650 u93 93),(R Z5038 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6410 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u128 128),Z7271,(R Z2504 u128 128),(R Z2504 u128 128)⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u84 Z901 84),(R (R Z5361 u100 100) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,(R (R Z6783 u16 16) u28 28),Z1825,Z1825⟩,⟨(R u57 Z3034 57),(R Z7589 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4297 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,(R Z5371 u124 124),Z932,Z932⟩,⟨Z1871,(R Z6790 u16 16),Z1871,Z1871⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7596 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4715 u117 117) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5555 u93 93) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),(R Z6917 u16 16),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3452⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4894 u76 76) u115 115) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1352,(R (R Z5775 u114 114) u117 117),Z1352,Z1352⟩,⟨Z2308,(R Z7118 u28 28),Z2308,Z2308⟩,Z3708⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5197,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1638,Z6506,Z1638,Z1638⟩,⟨(R u57 Z2524 57),(R Z7294 u16 16),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4374 u93 93) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5406 u114 114) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1924,Z6822,Z1924,Z1924⟩,⟨Z3319,Z7698,Z3319,Z3319⟩⟩,⟨⟨Z291,(R (R Z4787 u76 76) u100 100),Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z5611 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),(R Z6982 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3522⟩,⟨⟨Z457,(R Z4946 u114 114),Z457,Z457⟩,⟨Z1384,(R (R Z5839 u114 114) u117 117),Z1384,Z1384⟩,⟨(R u126 Z2380 126),Z7151,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3763⟩,⟨⟨Z699,Z5260,Z699,Z699⟩,⟨(R u65 Z1689 65),Z6715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z7370,Z2735,Z2735⟩,(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4490 u100 100) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z5467 u114 114),Z1046,Z1046⟩,⟨(R Z1973 u118 118),Z6849,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3373,(R Z7762 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4821 u76 76) u93 93) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5655 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2164 108),Z7054,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3610⟩,⟨⟨Z496,(R (R Z4977 u93 93) u124 124),Z496,Z496⟩,⟨(R (R Z1469 u30 30) u61 61),Z5998,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2425 u63 63),(R Z7195 u16 16),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3858⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5303 u115 115) u117 117),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1729,(R Z6738 u28 28),Z1729,Z1729⟩,⟨(R u120 Z2914 120),(R (R Z7445 u16 16) u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4190⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4614 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1095 54),(R Z5514 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2010 71),Z6890,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3424⟩,⟨⟨(R u71 Z362 71),(R (R Z4857 u76 76) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u93 93),Z5710,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2221 108),Z7083,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3651⟩,⟨⟨Z599,(R Z5016 u115 115),Z599,Z599⟩,⟨Z1564,Z6214,Z1564,Z1564⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7243,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3939⟩,⟨⟨(R u65 Z854 65),(R (R Z5336 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z6761,Z1788,Z1788⟩,⟨(R u121 Z2962 121),Z7494,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4237 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4308 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R Z5380 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1894,(R Z6796 u28 28),Z1894,Z1894⟩,⟨(R u126 Z3206 126),Z7612,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4743 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2064 120),(R Z6934 u16 16),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3488⟩,⟨⟨(R u65 Z422 65),(R Z4923 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,(R Z5794 u124 124),Z1359,Z1359⟩,⟨(R (R Z2318 u46 46) u61 61),Z7123,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3716⟩,⟨⟨Z679,(R Z5216 u114 114),Z679,Z679⟩,⟨Z1649,(R Z6550 u28 28),Z1649,Z1649⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7299 u16 16),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4407 u93 93) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z5420 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,Z6831,Z1937,Z1937⟩,⟨Z3325,(R Z7734 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z295,(R (R Z4794 u76 76) u115 115),Z295,Z295⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5621 u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),(R Z6994 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3547⟩,⟨⟨Z464,(R Z4952 u93 93),Z464,Z464⟩,⟨Z1388,(R (R (R Z5858 u114 114) u117 117) u124 124),Z1388,Z1388⟩,⟨(R u126 Z2388 126),Z7158,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3818⟩,⟨⟨Z703,(R Z5271 u114 114),Z703,Z703⟩,⟨(R u65 Z1698 65),Z6719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7406 u16 16),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4518,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5482 u114 114),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1977,Z6860,Z1977,Z1977⟩,⟨Z3380,Z7809,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z328 71),(R Z4830 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R (R Z5666 u100 100) u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2175 108),Z7061,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3615⟩,⟨⟨Z514,(R Z4985 u114 114),Z514,Z514⟩,⟨(R u126 Z1539 126),Z6018,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2429,Z7204,Z2429,Z2429⟩,Z3862⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5316,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6743,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u57 Z2941 57),(R (R Z7450 u16 16) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4644 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R (R Z5521 u93 93) u100 100),Z1110,Z1110⟩,⟨(R u71 Z2018 71),Z6894,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3430⟩,⟨⟨(R u71 Z366 71),(R (R Z4864 u76 76) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5721 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2225 108),Z7095,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3661⟩,⟨⟨Z620,(R Z5023 u114 114),Z620,Z620⟩,⟨Z1584,(R Z6318 u16 16),Z1584,Z1584⟩,⟨(R u108 Z2485 108),(R Z7251 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,(R Z3976 u76 76)⟩,⟨⟨Z882,Z5345,Z882,Z882⟩,⟨(R Z1813 u100 100),Z6772,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7541,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u115 115),Z5390,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1899,Z6807,Z1899,Z1899⟩,⟨(R u127 Z3256 127),Z7634,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z269,(R (R Z4747 u76 76) u117 117),Z269,Z269⟩,⟨(R u71 Z1158 71),(R (R (R Z5577 u93 93) u115 115) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2076 120),(R Z6941 u16 16),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3500⟩,⟨⟨(R u65 Z430 65),(R Z4933 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R (R Z5812 u117 117) u124 124),Z1369,Z1369⟩,⟨Z2334,(R Z7131 u28 28),Z2334,Z2334⟩,Z3737⟩,⟨⟨Z684,(R (R Z5231 u93 93) u117 117),Z684,Z684⟩,⟨(R Z1657 u128 128),Z6602,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2634 u52 52),Z7320,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4415 u93 93) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5427 u93 93) u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1954,(R Z6839 u28 28),Z1954,Z1954⟩,⟨Z3341,(R Z7743 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z304 7),(R Z4806 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),(R Z5630 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2125 121),Z7037,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3566⟩,⟨⟨Z485,(R Z4966 u93 93),Z485,Z485⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨(R u126 Z2394 126),(R Z7178 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3825⟩,⟨⟨(R u7 Z720 7),(R Z5286 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6724,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2838,(R Z7418 u16 16),Z2838,Z2838⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4570 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5488 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z6869,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3386⟩,⟨⟨Z334,(R (R (R Z4843 u76 76) u100 100) u114 114),Z334,Z334⟩,⟨(R u57 Z1244 57),(R (R Z5676 u100 100) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R Z7071 u16 16),Z2207,Z2207⟩,Z3620⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4998 u100 100) u117 117),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u126 Z1545 126),(R Z6110 u16 16),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2438,Z7219,Z2438,Z2438⟩,Z3868⟩,⟨⟨(R u1 Z823 1),(R Z5322 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6750,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7465 u16 16),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4218⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4666 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1124 u118 118),(R Z5532 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2023 71),Z6900,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3439⟩,⟨⟨(R u71 Z370 71),(R (R Z4877 u76 76) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1326,(R Z5734 u117 117),Z1326,Z1326⟩,⟨Z2241,Z7100,Z2241,Z2241⟩,Z3668⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5034 u124 124),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z6346 u16 16),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u108 Z2493 108),Z7258,(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R Z3988 u76 76)⟩,⟨⟨(R Z888 u20 20),(R Z5352 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1817 u115 115),(R Z6780 u16 16),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z3022 57),(R Z7578 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4354 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),(R Z5395 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1920 u117 117),Z6813,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7647 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z286,(R (R Z4780 u76 76) u117 117),Z286,Z286⟩,⟨(R u71 Z1167 71),(R Z5602 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6971,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3506⟩,⟨⟨Z446,Z4939,Z446,Z446⟩,⟨Z1376,(R Z5821 u124 124),Z1376,Z1376⟩,⟨(R Z2345 u125 125),Z7140,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3758⟩,⟨⟨Z692,(R Z5247 u100 100),Z692,Z692⟩,⟨(R u1 Z1666 1),Z6642,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2723 54),(R Z7355 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4442,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R (R Z5448 u100 100) u114 114),Z1030,Z1030⟩,⟨Z1963,(R Z6843 u28 28),Z1963,Z1963⟩,⟨Z3355,(R Z7751 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4813 u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1220 84),(R (R Z5639 u114 114) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7043 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3589⟩,⟨⟨(R Z489 u76 76),(R Z4972 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1425 84),Z5982,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2403,(R Z7190 u16 16),Z2403,Z2403⟩,Z3837⟩,⟨⟨Z798,(R Z5294 u117 117),Z798,Z798⟩,⟨Z1717,(R Z6733 u16 16),Z1717,Z1717⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7436 u16 16),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,(R Z4102 u115 115)⟩⟩,⟨⟨⟨Z88,Z4590,Z88,Z88⟩,⟨(R u54 Z1083 54),(R (R Z5497 u114 114) u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1995 7),(R Z6886 u16 16),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3413⟩,⟨⟨(R u7 Z340 7),(R Z4850 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R (R Z5687 u100 100) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u44 44),(R Z7076 u16 16),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3644⟩,⟨⟨Z548,(R Z5008 u117 117),Z548,Z548⟩,⟨Z1554,Z6142,Z1554,Z1554⟩,⟨(R Z2449 u79 79),(R Z7228 u28 28),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3907⟩,⟨⟨(R u65 Z847 65),(R Z5332 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z6755,Z1771,Z1771⟩,⟨(R u121 Z2955 121),(R Z7471 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4228⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4687 u114 114) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1128 u118 118),(R (R Z5545 u93 93) u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2041,Z6906,Z2041,Z2041⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R (R Z4887 u76 76) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R Z5759 u124 124),Z1338,Z1338⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z7107,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,Z3691⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5043 u114 114) u117 117),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6418,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z7272,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u84 Z902 84),Z5364,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z6785 u16 16),Z1831,Z1831⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7590 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4298 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R Z5376 u114 114),Z935,Z935⟩,⟨Z1879,Z6793,Z1879,Z1879⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7598,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4716 u117 117) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5560 u93 93) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6918,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3454⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4896 u76 76) u115 115) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,(R (R Z5777 u114 114) u124 124),Z1353,Z1353⟩,⟨Z2310,Z7119,Z2310,Z2310⟩,Z3710⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5202 u114 114),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1640,Z6514,Z1640,Z1640⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z7295 u16 16),(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4377 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),(R (R Z5408 u115 115) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1925,Z6823,Z1925,Z1925⟩,⟨Z3321,Z7707,Z3321,Z3321⟩⟩,⟨⟨Z292,(R Z4788 u76 76),Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z5613 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2105,Z6983,Z2105,Z2105⟩,Z3524⟩,⟨⟨Z459,(R Z4947 u115 115),Z459,Z459⟩,⟨Z1385,(R (R Z5841 u114 114) u124 124),Z1385,Z1385⟩,⟨(R u126 Z2382 126),Z7152,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3776⟩,⟨⟨Z700,(R Z5262 u114 114),Z700,Z700⟩,⟨(R u65 Z1692 65),(R Z6716 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7372,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4492 u100 100) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,(R Z5469 u117 117),Z1049,Z1049⟩,⟨(R Z1974 u118 118),Z6853,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),(R (R Z5657 u100 100) u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2166 108),Z7056,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3611⟩,⟨⟨Z499,Z4981,Z499,Z499⟩,⟨(R (R Z1470 u30 30) u61 61),Z6002,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2426 u63 63),(R Z7197 u16 16),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3859⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5308 u117 117) u124 124),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1734,Z6740,Z1734,Z1734⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z7446 u16 16) u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4616 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5516 u93 93) u115 115),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z6891 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3425⟩,⟨⟨(R u71 Z363 71),(R Z4860 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,(R Z5711 u114 114),Z1288,Z1288⟩,⟨(R u108 Z2222 108),Z7084,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3654⟩,⟨⟨Z602,(R Z5017 u117 117),Z602,Z602⟩,⟨Z1574,(R Z6294 u16 16),Z1574,Z1574⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z7248 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,(R Z3973 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5338 u93 93) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,(R Z6764 u16 16),Z1789,Z1789⟩,⟨(R u121 Z2963 121),(R Z7502 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4238 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4316 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z5382,Z943,Z943⟩,⟨Z1895,Z6799,Z1895,Z1895⟩,⟨(R u126 Z3209 126),Z7613,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4744 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5570 u93 93) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2070 120),(R (R Z6936 u16 16) u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3489⟩,⟨⟨(R u65 Z424 65),Z4924,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R Z5796 u114 114),Z1361,Z1361⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7128 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3722⟩,⟨⟨Z680,(R Z5218 u117 117),Z680,Z680⟩,⟨(R Z1654 u128 128),(R Z6566 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2629,(R Z7300 u16 16),Z2629,Z2629⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4408 u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5422 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u54 Z1940 54),Z6832,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3326,(R Z7736 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z296,(R (R Z4795 u76 76) u117 117),Z296,Z296⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5626 u114 114),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),(R Z6995 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3550⟩,⟨⟨Z465,(R Z4960 u114 114),Z465,Z465⟩,⟨Z1389,(R (R (R Z5864 u115 115) u117 117) u124 124),Z1389,Z1389⟩,⟨(R u126 Z2390 126),Z7164,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3821⟩,⟨⟨Z704,(R Z5273 u117 117),Z704,Z704⟩,⟨(R u65 Z1700 65),Z6720,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7413 u16 16) u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4532 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5483 u115 115),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z6862,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3382,Z7824,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4832 u76 76) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5668 u100 100) u117 117),Z1235,Z1235⟩,⟨(R u108 Z2177 108),(R Z7068 u16 16),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3616⟩,⟨⟨Z515,(R Z4987 u117 117),Z515,Z515⟩,⟨(R u126 Z1541 126),Z6026,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2430 127),Z7208,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3863⟩,⟨⟨Z811,Z5318,Z811,Z811⟩,⟨(R Z1760 u100 100),Z6745,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2945 57),(R (R Z7452 u16 16) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4212⟩⟩,⟨⟨⟨Z141,(R Z4650 u114 114),Z141,Z141⟩,⟨Z1114,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6895,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3433⟩,⟨⟨(R u71 Z367 71),(R (R Z4866 u76 76) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5728 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2226,Z7096,Z2226,Z2226⟩,Z3663⟩,⟨⟨Z621,(R Z5025 u117 117),Z621,Z621⟩,⟨(R u127 Z1586 127),(R Z6322 u16 16),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u108 Z2487 108),(R Z7252 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,(R Z3982 u76 76)⟩,⟨⟨Z884,(R Z5346 u114 114),Z884,Z884⟩,⟨(R (R Z1814 u100 100) u115 115),Z6774,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z3018,Z7547,Z3018,Z3018⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4345 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z997 84),(R Z5391 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R Z6808 u28 28),Z1902,Z1902⟩,⟨(R u127 Z3257 127),(R Z7644 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z270,(R (R Z4749 u76 76) u124 124),Z270,Z270⟩,⟨(R u71 Z1161 71),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),Z6959,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R Z4935 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5817 u114 114),Z1372,Z1372⟩,⟨Z2336,(R Z7132 u28 28),Z2336,Z2336⟩,Z3754⟩,⟨⟨Z689,(R (R Z5233 u93 93) u124 124),Z689,Z689⟩,⟨(R Z1658 u128 128),Z6610,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2635 u52 52),(R Z7322 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4026 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4416 u93 93) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5429 u93 93) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1957,(R Z6840 u28 28),Z1957,Z1957⟩,⟨Z3351,(R Z7747 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4807 u76 76) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5632 u114 114),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2126 121),(R Z7038 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3569⟩,⟨⟨Z486,(R Z4968 u93 93),Z486,Z486⟩,⟨Z1393,(R Z5970 u16 16),Z1393,Z1393⟩,⟨Z2396,Z7181,Z2396,Z2396⟩,Z3830⟩,⟨⟨(R u7 Z722 7),(R Z5288 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z6726,Z1706,Z1706⟩,⟨(R Z2848 u56 56),(R (R Z7424 u16 16) u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4576 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5490 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6875,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3388⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R (R Z5681 u100 100) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2210 u44 44),(R (R Z7072 u16 16) u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3635⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5000 u100 100) u124 124),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u126 Z1546 126),Z6122,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2439 127),Z7220,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3875⟩,⟨⟨(R u65 Z840 65),(R Z5323 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6751,Z1765,Z1765⟩,⟨(R u121 Z2949 121),(R Z7467 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4220⟩⟩,⟨⟨⟨Z163,(R (R Z4675 u114 114) u115 115),Z163,Z163⟩,⟨(R Z1125 u118 118),(R (R Z5536 u93 93) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,(R Z6902 u16 16),Z2030,Z2030⟩,Z3441⟩,⟨⟨Z386,(R (R Z4881 u76 76) u124 124),Z386,Z386⟩,⟨Z1328,(R (R Z5739 u114 114) u117 117),Z1328,Z1328⟩,⟨(R u108 Z2269 108),Z7101,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3670⟩,⟨⟨(R Z647 u79 79),(R Z5036 u114 114),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1606,(R Z6362 u28 28),Z1606,Z1606⟩,⟨Z2495,Z7265,Z2495,Z2495⟩,(R Z3990 u76 76)⟩,⟨⟨(R u84 Z891 84),(R (R Z5357 u100 100) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1819,(R Z6781 u16 16),Z1819,Z1819⟩,⟨(R u57 Z3032 57),Z7581,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4355 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5397 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1921 u117 117),Z6815,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7689 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z287,(R (R Z4782 u76 76) u124 124),Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5604 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),(R Z6972 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3517⟩,⟨⟨Z452,Z4942,Z452,Z452⟩,⟨Z1378,(R (R Z5824 u114 114) u117 117),Z1378,Z1378⟩,⟨(R Z2346 u125 125),Z7145,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3759⟩,⟨⟨Z693,(R (R Z5252 u100 100) u114 114),Z693,Z693⟩,⟨(R u1 Z1672 1),Z6678,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2725 54),(R Z7356 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩,(R (R Z4041 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4448 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z5450 u100 100) u117 117),Z1032,Z1032⟩,⟨Z1965,(R Z6845 u28 28),Z1965,Z1965⟩,⟨Z3357,(R Z7753 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4816 u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5641 u114 114) u124 124),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7044,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3591⟩,⟨⟨(R Z490 u76 76),(R (R Z4973 u93 93) u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1431 84),Z5986,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2405,(R Z7191 u16 16),Z2405,Z2405⟩,Z3839⟩,⟨⟨Z799,(R (R Z5298 u114 114) u115 115),Z799,Z799⟩,⟨Z1723,Z6734,Z1723,Z1723⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7437 u16 16),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4594,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5499 u115 115) u117 117),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6887,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3415⟩,⟨⟨(R u7 Z341 7),(R Z4851 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2217 108),(R Z7077 u16 16),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3645⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z5010 u124 124),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1555,(R Z6174 u16 16),Z1555,Z1555⟩,⟨Z2454,Z7231,Z2454,Z2454⟩,Z3915⟩,⟨⟨(R u65 Z849 65),(R Z5333 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6756,Z1773,Z1773⟩,⟨(R u121 Z2956 121),(R Z7473 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4229 u114 114)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4688 u114 114) u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,(R (R Z5547 u93 93) u117 117),Z1129,Z1129⟩,⟨Z2048,(R Z6907 u28 28),Z2048,Z2048⟩,Z3447⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4889 u76 76) u114 114) u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1339,(R Z5766 u124 124),Z1339,Z1339⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R Z7108 u28 28),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,Z3696⟩,⟨⟨Z652,(R (R Z5045 u114 114) u124 124),Z652,Z652⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6430,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z7273,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u84 Z904 84),Z5365,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6786 u16 16),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7591 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4291 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26738 ok26738)
