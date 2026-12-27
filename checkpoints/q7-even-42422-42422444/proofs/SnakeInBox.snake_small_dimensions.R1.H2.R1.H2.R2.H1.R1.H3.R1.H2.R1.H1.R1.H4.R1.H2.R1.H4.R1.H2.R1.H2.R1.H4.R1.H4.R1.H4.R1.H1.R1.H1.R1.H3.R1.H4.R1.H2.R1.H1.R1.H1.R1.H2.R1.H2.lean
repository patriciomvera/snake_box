import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35093 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 13422362682) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 8634112164368642523208) (lf 13490495683) (lf 13490495683)) (node (lf 131407411765419) (lf 7453160220494521352200) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9740205143287027277830) (lf 12886007872) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 96218878664867) (lf 16644030584) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314768067) (lf 1130493675550572552) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056439) (lf 675621314274443284) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 126458468032614) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 7379562419573154644020) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 1130522263792844822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 107762877497376) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929301) (lf 1008923974476415000) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559213) (lf 1053947873035026490) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1130507971483648042) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 111062486171696) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 128655746220096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118210990497987) (lf 1117015867252473942) (lf 118210990497987) (lf 118210990497987)) (node (lf 1957999) (lf 7305703361494888349704) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 16107266160) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 900814488306401324) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1103500665089097736) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 118757188632596) (lf 8121147495) (lf 8121147495))) (node (node (lf 3556941843) (lf 94568200896536) (lf 3556941843) (lf 3556941843)) (node (lf 3557187603) (lf 900819985864540214) (lf 3557187603) (lf 3557187603)) (node (lf 8120901719) (lf 1103472079396962336) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 7969786163542802956324) (lf 3211529) (lf 3211529))) (node (node (lf 10404224882845061103626) (lf 8634103130781108699160) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565935550638) (lf 128657893703738) (lf 105565935550638) (lf 105565935550638)) (node (lf 9003074083391570215076) (lf 1130514568956166192) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 108864805060676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199971) (lf 126458199326806) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101460469257547055112) (lf 1080990369036763238) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132507192090855) (lf 8781623031379431981064) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187975) (lf 963870384875814966) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 963864886713696300) (lf 3288719399) (lf 3288719399)) (node (lf 16175079625) (lf 1103489670241091596) (lf 16175079625) (lf 16175079625)) (node (lf 2039929) (lf 7010483406417541988374) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 7895981166252251250712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995733) (lf 8855301946572114755638) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622395033) (lf 1130496975964553252) (lf 123709622395033) (lf 123709622395033)) (node (lf 3326223) (lf 7453277330577507614758) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 125355869110316) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305052832) (lf 8486466149786613104704) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15503777959) (lf 2056286) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 8781532989073698357310) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 119856969080856) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 16644833400) (lf 11208532105) (lf 11208532105)) (node (lf 1777865) (lf 1035953267077333092) (lf 1777865) (lf 1777865)) (node (lf 16175194289) (lf 7969786150348663422988) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214731789) (lf 1026930675263766600) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 819754092120686644) (lf 12819226791) (lf 12819226791)) (node (lf 729171) (lf 1130507970007253012) (lf 729171) (lf 729171)) (node (lf 2007229) (lf 855766398881218582) (lf 2007229) (lf 2007229))) (node (node (lf 7896026205551422750854) (lf 864774695634288664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 1053965470321688630) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913288357382309134366) (lf 1130496976098770982) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277089) (lf 909818390502785062) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808763408) (lf 131953475846196) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161584323) (lf 1116998269160849472) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 1130534361507938372) (lf 2040037) (lf 2040037)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 15301640250) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 8855491107652069310536) (lf 1630279) (lf 1630279)) (node (lf 9224435015574619766954) (lf 87970057289736) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10268844169) (lf 1785995) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 8855247897879028072492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663117) (lf 1130496974085505032) (lf 1663117) (lf 1663117)) (node (lf 2056419) (lf 7231844334202947633172) (lf 2056419) (lf 2056419))) (node (node (lf 5570224147) (lf 128657491320938) (lf 5570224147) (lf 5570224147)) (node (lf 11879686289) (lf 8486403092794760036404) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 1130493676758532122) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 10738188320) (lf 3260675) (lf 3260675))) (node (node (lf 119307817394327) (lf 8855401009271242670104) (lf 119307817394327) (lf 119307817394327)) (node (lf 35738356244535) (lf 963880277192015930) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1103500667370799146) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7453340386469849055280) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3539315) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 117661166649416) (lf 15369281699) (lf 15369281699)) (node (lf 127008023044291) (lf 8855473100950141190230) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929839) (lf 108860778528776) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11611021453) (lf 16644137080) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059277) (lf 1080958476085575724) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 1103512759717183496) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 7969849205141493235732) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516071190661) (lf 105563317338136) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 1035927976698921014) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 1103478676466827296) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 111061680865316) (lf 3326217) (lf 3326217))) (node (node (lf 120407194820755) (lf 1035911485635477528) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015575691422) (lf 125352782102586) (lf 105015575691422) (lf 105015575691422)) (node (lf 65428391780391) (lf 1103512762401538096) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244351) (lf 130855037943876) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 14362329174) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 128657491214442) (lf 13490512069) (lf 13490512069)) (node (lf 1080995317913796814) (lf 7453178237092054122508) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1302667) (lf 100064014286859) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 1026943871886327852) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1103500665357533196) (lf 1728595) (lf 1728595)) (node (lf 25233924184) (lf 96767089967126) (lf 25233924184) (lf 25233924184))) (node (node (lf 87421443301523) (lf 9150359763266782461976) (lf 87421443301523) (lf 87421443301523)) (node (lf 1098981675319574676) (lf 8633977046484216512566) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867454570648) (lf 16845668388) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3277079) (lf 111061815083046) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 136350985551916) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231053472) (lf 1035947773948379200) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407143297191) (lf 1130511271360757822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408201) (lf 972881979425620030) (lf 3408201) (lf 3408201)))) (node (node (node (lf 581639) (lf 1080947482513244184) (lf 581639) (lf 581639)) (node (lf 1368201) (lf 131956697071716) (lf 1368201) (lf 1368201)) (node (lf 1663051) (lf 9150639029324633423974) (lf 1663051) (lf 1663051)) (node (lf 1974449) (lf 118756651761676) (lf 1974449) (lf 1974449))) (node (node (lf 3288604689) (lf 1053952273296474184) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 981884786404933684) (lf 1450033) (lf 1450033)) (node (lf 729157) (lf 1130491477466808342) (lf 729157) (lf 729157)) (node (lf 1720444884563640414) (lf 7969903249436533407766) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48929945346069) (lf 83571339903000) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220161190) (lf 8855464076158700388406) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248821409) (lf 1130507971215212582) (lf 17248821409) (lf 17248821409)) (node (lf 3162407) (lf 7969786166841337839658) (lf 3162407) (lf 3162407))) (node (node (lf 106113677861009) (lf 105565330604086) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235342531) (lf 8486466154184659615816) (lf 15235342531) (lf 15235342531)) (node (lf 2040009) (lf 1103500669518282826) (lf 2040009) (lf 2040009)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 16643981370) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1080973870188331080) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941739) (lf 7231871349203642138632) (lf 1941739) (lf 1941739))) (node (node (lf 221195) (lf 15301927012) (lf 221195) (lf 221195)) (node (lf 1053937981793255562) (lf 7379517379178834346028) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1941645) (lf 16845438984) (lf 1941645) (lf 1941645)) (node (lf 1859763) (lf 738671709057744916) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 1035953267681312868) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 963869284760207412) (lf 12953460881) (lf 12953460881)) (node (lf 1108004270019068102) (lf 16845586458) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 1026940572009267224) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956087) (lf 1117002666804314170) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 16443113520) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7969876242132420296752) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 126457259802696) (lf 12148056197) (lf 12148056197)) (node (lf 8486466157489772093574) (lf 1080981566769725526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574799) (lf 130851011411976) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 139271) (lf 900814492802809900) (lf 139271) (lf 139271)) (node (lf 6936768500368374268044) (lf 8855301941074556616748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1974479) (lf 1130491476795719692) (lf 1974479) (lf 1974479)) (node (lf 7986667575) (lf 891794096388620308) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 15033630744) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388627) (lf 100064014319670) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 1130507970812559392) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260685) (lf 7453340379872779288612) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 98967589650476) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028256) (lf 128651317035066) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 16443277380) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408193) (lf 130855172161606) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 15033491467) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 15705260138) (lf 12282290339) (lf 12282290339)) (node (lf 13490512009) (lf 1053968771675144294) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317645164718) (lf 7453223273088327909388) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433735) (lf 126452897726522) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 1026915281496997932) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 1130491477332590612) (lf 5839151171) (lf 5839151171)) (node (lf 2056411) (lf 108861718052886) (lf 2056411) (lf 2056411))) (node (node (lf 118209782161559) (lf 8486313005409049673752) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 8412679167994082541622) (lf 1499191) (lf 1499191)) (node (lf 137453652033738) (lf 1130511269615927332) (lf 137453652033738) (lf 137453652033738)) (node (lf 3162395) (lf 7231979452087373643814) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 105565196386356) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8634103152771341254720) (lf 5033730115) (lf 5033730115)) (node (lf 16711999717) (lf 138001460740158) (lf 16711999717) (lf 16711999717)) (node (lf 3195211) (lf 972888576495386698) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1630343) (lf 11543863340) (lf 1630343) (lf 1630343)) (node (lf 1450121) (lf 131956831289446) (lf 1450121) (lf 1450121)) (node (lf 12175328513094792527882) (lf 1117021358905032810) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811091) (lf 7453340366678639755276) (lf 811091) (lf 811091))) (node (node (lf 1187981) (lf 123159664713814) (lf 1187981) (lf 1187981)) (node (lf 62125695672337) (lf 819754096684089396) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257321074708) (lf 1103478675795738646) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17249018081) (lf 7453232287984164061210) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143619751945) (lf 8486367048604578218008) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 1053942376819408950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 1130514568285077542) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 118758665027626) (lf 3309863) (lf 3309863))) (node (node (lf 1008894837821472912) (lf 15033876534) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 963880279876485192) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 1130534362850115672) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 14631305280) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 119861129756758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 93467615510536) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269899) (lf 15435874315) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 8855256905078282829868) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1103490769484300296) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 104463537258516) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 1080992560946429963) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 123157382938676) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 1130514567479771162) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3514795) (lf 93469494558756) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 1080987066072694808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 96114251527134608588390430) (lf 15034171450) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603336999258325028) (lf 1103489672657010736) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 108864402407486) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 13422805064) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1053967671760863332) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833839) (lf 8781505937789120135176) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385031) (lf 94567329153068) (lf 385031) (lf 385031)) (node (lf 8707709974640019669132) (lf 8633977040986658373676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1974473) (lf 1130500272888872972) (lf 1974473) (lf 1974473)) (node (lf 16577781975) (lf 5903651740395191353366) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830433718291) (lf 131951596797976) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347856916) (lf 1008911881861595190) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709622509721) (lf 1130522264463933472) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211535) (lf 7453376408669798318116) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 109962706092076) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 8486403099391829803072) (lf 106115691421857) (lf 106115691421857)) (node (lf 16577847527) (lf 16845979722) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 14496284760) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 810731504870522904) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 15302656100) (lf 15503646887) (lf 15503646887)) (node (lf 1646789) (lf 128657893867626) (lf 1646789) (lf 1646789)) (node (lf 202317723713584) (lf 93467883945996) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695919) (lf 8456192011) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8855491092258906521644) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1103478675661520916) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 130851950936086) (lf 2105589) (lf 2105589))) (node (node (lf 6715326495144419672198) (lf 7896026202248525037592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 963870384271835190) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364418639) (lf 1130514568150859812) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326235) (lf 7969876236634862157862) (lf 3326235) (lf 3326235))) (node (node (lf 35736342749209) (lf 15033860148) (lf 35736342749209) (lf 35736342749209)) (node (lf 6644359235) (lf 1035933475868033088) (lf 6644359235) (lf 6644359235)) (node (lf 1974503) (lf 1103500669115629636) (lf 1974503) (lf 1974503)) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 12080734260) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 136355146301546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772246211) (lf 1130485978969063432) (lf 15772246211) (lf 15772246211)) (node (lf 2023669) (lf 7453376395475658784780) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 1080981567373705302) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 123157382381620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 1130507970141470742) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 118757591285786) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573015638421454868) (lf 1008916277894905880) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1414164371814629402) (lf 963875879145439290) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459523) (lf 1130534359494672422) (lf 7181459523) (lf 7181459523)) (node (lf 3244331) (lf 7969903260431649685546) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453030032) (lf 131953610063926) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 6778593349) (lf 1053965471529648200) (lf 6778593349) (lf 6778593349)) (node (lf 131407546245347) (lf 81372987424776) (lf 131407546245347) (lf 131407546245347)) (lf 3506533))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 14362001466) (lf 3422871587) (lf 3422871587)) (node (lf 15369543875) (lf 8855473093253559795784) (lf 15369543875) (lf 15369543875)) (node (lf 9224444023324234498250) (lf 7969669054559328321544) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 9731907717) (lf 12885426187) (lf 9731907717) (lf 9731907717)) (node (lf 129204361732267) (lf 6715425585324827770924) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 1103473177297993736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023651) (lf 7453178241490100633620) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 126458468065382) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 981890283963154484) (lf 12953460911) (lf 12953460911)) (node (lf 103367511405016791359471638) (lf 137998776385558) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 108862389141536) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 8412679151501408124952) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 1080969471201902650) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 1130511270018580522) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 118759067680816) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 131954281152576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007083520195) (lf 123159664640086) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929895) (lf 7969786148149640167432) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1206973497100812292) (lf 16643981319) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915728511147) (lf 963864884029112364) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695947) (lf 1130522262853320712) (lf 1695947) (lf 1695947)) (node (lf 8121147479) (lf 9932881940) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556974613) (lf 98966247473176) (lf 3556974613) (lf 3556974613)) (node (lf 3959873587) (lf 963870381587251254) (lf 3959873587) (lf 3959873587)) (node (lf 5973401625) (lf 1130493677161185312) (lf 5973401625) (lf 5973401625)) (node (lf 3227913) (lf 104464611000356) (lf 3227913) (lf 3227913))) (node (node (lf 1270031589404983306) (lf 8855464059666025971736) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105565935550622) (lf 136354475212858) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892455) (lf 1103500667773452336) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 111063828348996) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 128657222615126) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477229061188665352) (lf 126458467958886) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 132507192090799) (lf 81373255860236) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302673) (lf 1026920779659116598) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1035947772606201900) (lf 4228259887) (lf 4228259887)) (node (lf 15101141137) (lf 1103490769752735756) (lf 15101141137) (lf 15101141137)) (node (lf 206716307161176) (lf 7453223278585886048278) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517438318590189256710) (lf 8412490000317058220056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 9150449851752004452406) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930329) (lf 1103478676735262756) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162391) (lf 104464745218086) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 126455380754476) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231151792) (lf 8855401031261475225664) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407143526599) (lf 16443621486) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 7969885257028256448574) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 1026904287253135384) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 1835134) (lf 1368229) (lf 1368229)) (node (lf 14564270217) (lf 8855491123045232099428) (lf 14564270217) (lf 14564270217)) (node (lf 1974509) (lf 104463000387596) (lf 1974509) (lf 1974509))) (node (node (lf 3288473613) (lf 1026930675532202056) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 7084369478396991160372) (lf 16040452263) (lf 16040452263)) (node (lf 5973368901) (lf 1103492969312894996) (lf 5973368901) (lf 5973368901)) (node (lf 1941693) (lf 7453367393773962166294) (lf 1941693) (lf 1941693))) (node (node (lf 1253401) (lf 963853888912834584) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 123157517156406) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357382309134366) (lf 1130500274633703462) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178789) (lf 96768432144426) (lf 3178789) (lf 3178789))) (node (node (lf 106113677910169) (lf 136351522422836) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235326147) (lf 981902379933417544) (lf 15235326147) (lf 15235326147)) (node (lf 1876169) (lf 1130514570432561222) (lf 1876169) (lf 1876169)) (lf 3342681)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 15435874362) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 9150639012831959007304) (lf 47833655337027) (lf 47833655337027)) (node (lf 9224444022773874507946) (lf 7969714090555602108424) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 13490135177) (lf 1835143) (lf 13490135177) (lf 13490135177)) (node (lf 8633859947400709554314) (lf 810742499382820908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624713357) (lf 1103478674856214536) (lf 13624713357) (lf 13624713357)) (node (lf 2056403) (lf 7453205263087864905748) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 14630838398) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 900818889976905780) (lf 16174686381) (lf 16174686381)) (node (lf 119311441649815) (lf 1130494776270176282) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 7453340377673756033056) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507017) (lf 9150548914451132366872) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738356244527) (lf 119860189790266) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 1130522265135022122) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 7969849220534656024624) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 14631370824) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 9150621006130030886998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574823) (lf 111059801817096) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11610988677) (lf 1032199) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 94566456180780) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1130534357481406472) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 8781505944386189901844) (lf 8523800631) (lf 8523800631))) (node (node (lf 810731505810817156) (lf 109961363914776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 1053942375476838454) (lf 12148170915) (lf 12148170915)) (node (lf 8120901705) (lf 1130500274231050272) (lf 8120901705) (lf 8120901705)) (node (lf 3178765) (lf 118758262374436) (lf 3178765) (lf 3178765))) (node (node (lf 86871821664394) (lf 9150638986443679940632) (lf 86871821664394) (lf 86871821664394)) (node (lf 1581121) (lf 1053968763756265530) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1130534360165761072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 111063962566726) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 1835226) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 131956026097776) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317913796782) (lf 87970325725196) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1433739) (lf 105557411708939) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 1080987067414872108) (lf 7449468971) (lf 7449468971)) (node (lf 712787) (lf 137998105296908) (lf 712787) (lf 712787)) (node (lf 16712130777) (lf 7453277321781414592534) (lf 16712130777) (lf 16712130777))) (node (node (lf 100615582834835) (lf 774702707247513624) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098977826827436180) (lf 8855337975369133785142) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117012018962432152) (lf 1103486373316771876) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293463) (lf 118758396592166) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 11543756844) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620096835744) (lf 1053962172457893952) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 135805189808295) (lf 1130512370872401982) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457353) (lf 8781623061066245931070) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122439) (lf 1116976279532273688) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 136354743648356) (lf 11879620745) (lf 11879620745)) (node (lf 1486230763019452426) (lf 9150666050922397696102) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17248952497) (lf 9396011020) (lf 17248952497) (lf 17248952497))) (node (node (lf 9731940489) (lf 1080973870792310856) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 1008906384169156660) (lf 35737416622125) (lf 35737416622125)) (node (lf 729109) (lf 1103472078725873686) (lf 729109) (lf 729109)) (node (lf 1720444884563640382) (lf 7010483408616565243930) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143619768329) (lf 7379562404179991855128) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 1026920779055136822) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 140752589619360) (lf 1103489671985922086) (lf 140752589619360) (lf 140752589619360)) (node (lf 3211559) (lf 104465013653546) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454617) (lf 109963377180726) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161633475) (lf 8634040106774604464200) (lf 14161633475) (lf 14161633475)) (node (lf 1117024664420122824) (lf 138002266046538) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 1032250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1117002667207360584) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726061) (lf 7305658325498614562824) (lf 15906726061) (lf 15906726061))) (node (node (lf 352267) (lf 15301959780) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 7896026213243641315372) (lf 1417261) (lf 1417261)) (node (lf 129755929673868) (lf 1103486371437723656) (lf 129755929673868) (lf 129755929673868)) (node (lf 1728691) (lf 91269397528596) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 1080989263955099748) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 123159933517876) (lf 16174817457) (lf 16174817457)) (node (lf 972895731106496662) (lf 1130507970409906202) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3416479) (lf 909815091967901728) (lf 3416479) (lf 3416479))) (node (node (lf 119307817394313) (lf 119856969007128) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956079) (lf 109959619084346) (lf 69823350956079) (lf 69823350956079)) (node (lf 55531981545509) (lf 16845766704) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522869) (lf 7969885249331675054128) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 128656283091016) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 1117010363788755030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574767) (lf 7231979435594699227144) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 253969) (lf 1035922481624170540) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 864785694911365164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101190345) (lf 1103472078054785036) (lf 15101190345) (lf 15101190345)) (node (lf 16712130791) (lf 909808494898135060) (lf 16712130791) (lf 16712130791))) (node (node (lf 98966046916740) (lf 125354526933016) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482805) (lf 7379562420672666271798) (lf 1482805) (lf 1482805)) (node (lf 12691900403601495359512) (lf 1103489671583268896) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293453) (lf 7969849213937586257956) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 131949851967546) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012120989734) (lf 16443293766) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440961) (lf 118760812511306) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 10201653272) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 16107913328) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 1080990369439416422) (lf 14564270279) (lf 14564270279)) (node (lf 1076488969238724782) (lf 7969732107153134878732) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695879) (lf 128652189450298) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 8634112148975479734316) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 1103472078591655956) (lf 5839151123) (lf 5839151123)) (node (lf 2105595) (lf 111060741341206) (lf 2105595) (lf 2105595))) (node (node (lf 100615985488019) (lf 8855247886883911794712) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307680295) (lf 8486466144289054965814) (lf 34638307680295) (lf 34638307680295)) (node (lf 137453652033690) (lf 1103490771363348516) (lf 137453652033690) (lf 137453652033690)) (node (lf 3195163) (lf 7969849215037097885734) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 109963242962996) (lf 12819095703) (lf 12819095703)) (node (lf 5570601027) (lf 1026926276613275712) (lf 5570601027) (lf 5570601027)) (node (lf 15504023753) (lf 1130534361105285182) (lf 15504023753) (lf 15504023753)) (node (lf 3244363) (lf 8781623067663315697738) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 12080021511) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 136354877866086) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698537163) (lf 1117024657439916144) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 7969849200743446724620) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 123159664746582) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446929) (lf 864790088797077556) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 1130500273559961622) (lf 1761367) (lf 1761367)) (node (lf 17249018049) (lf 7453250302382673575962) (lf 17249018049) (lf 17249018049))) (node (node (lf 48930482233365) (lf 9150449835259330035736) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576050203) (lf 1080963974583681078) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 1103500667102363686) (lf 6778806339) (lf 6778806339)) (node (lf 3326247) (lf 130853293113386) (lf 3326247) (lf 3326247))) (node (node (lf 1008911880453079192) (lf 125356540198966) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4899512387) (lf 1053962172994764872) (lf 4899512387) (lf 4899512387)) (node (lf 1630363545429098538) (lf 138004682096734) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 15033958464) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768226848774) (lf 1026943874704900182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941733) (lf 7969759126551875895304) (lf 1941733) (lf 1941733))) (node (node (lf 1400971) (lf 15436177510) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1130512367248523272) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 107762072190996) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 1117021359777448042) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 8855473082258443518004) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 1130522264061280282) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3547567) (lf 7969759141945038684196) (lf 3547567) (lf 3547567))) (node (node (lf 972865490711134344) (lf 1117015863091724312) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691372719) (lf 126458467762234) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848296484) (lf 1130511270421233712) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359035) (lf 111063425695806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 14631485526) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 1117018066544164964) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 7453367386077380771848) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 98964502642699) (lf 647199) (lf 647199)) (node (lf 8707709976289488437388) (lf 9150485875051465343020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974497) (lf 16442818572) (lf 1974497) (lf 1974497)) (node (lf 16577781943) (lf 7010456384819777716246) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836387863) (lf 136349643374616) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 8412580088802280210486) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441666201) (lf 137999447474208) (lf 119311441666201) (lf 119311441666201)) (node (lf 3244303) (lf 93469628776486) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 117659287601196) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 8633977051981774651456) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911047) (lf 16443441240) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 130856380121176) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 819738704125280280) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 15436873830) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495625) (lf 131956428750960) (lf 13490495625) (lf 13490495625)) (node (lf 24696987696) (lf 7969759128750899150860) (lf 24696987696) (lf 24696987696))) (node (node (lf 7600842271574581133446) (lf 963875882433953856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 1053936879261270060) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1130500273425743892) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 7305766419586253045782) (lf 2105581) (lf 2105581))) (node (node (lf 7895918115861830975622) (lf 8412535036313332006936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503578662) (lf 123159933534262) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418591) (lf 1103500666968145956) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178785) (lf 7453376409769309945894) (lf 3178785) (lf 3178785))) (node (node (lf 35736342700049) (lf 125356405981236) (lf 35736342700049) (lf 35736342700049)) (node (lf 5570650179) (lf 8855491103254022799424) (lf 5570650179) (lf 5570650179)) (node (lf 2040039) (lf 1130522266879852612) (lf 2040039) (lf 2040039)) (lf 3473749))) (node (node (node (lf 79791760533807327459983364) (lf 12214255623) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 15704506474) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772377291) (lf 1130488177992351752) (lf 15772377291) (lf 15772377291)) (node (lf 2007267) (lf 82473304375316) (lf 2007267) (lf 2007267))) (node (node (lf 1319057) (lf 1117010364392734806) (lf 1319057) (lf 1319057)) (node (lf 91882494649641645491191824) (lf 1053941275965210676) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470535) (lf 1130511268676403222) (lf 52232641470535) (lf 52232641470535)) (node (lf 1157561459784024256) (lf 91270202834976) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10330573011789929414664) (lf 8633977029991542095896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1414164371814563866) (lf 119859652853818) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181459491) (lf 1130500274902138922) (lf 7181459491) (lf 7181459491)) (node (lf 3260715) (lf 104465416306736) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 136351656640566) (lf 1335331) (lf 1335331)) (node (lf 4899512325) (lf 1117015866312949832) (lf 4899512325) (lf 4899512325)) (node (lf 130307900334283) (lf 7453151213295266594824) (lf 130307900334283) (lf 130307900334283)) (lf 3539301))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1785914) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 9150620998433449492552) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234498218) (lf 84671522357256) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10268778629) (lf 13422878792) (lf 10268778629) (lf 10268778629)) (node (lf 129204227498147) (lf 810742494819418156) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663173) (lf 1130494775062216712) (lf 1663173) (lf 1663173)) (node (lf 2023635) (lf 7969687075554907602964) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 128657491050503) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 864790092957876276) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 1130534358420930582) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 111061412429856) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507029) (lf 8486466127796380549144) (lf 119307280507029) (lf 119307280507029)) (node (lf 105565801316524) (lf 1116998268757737530) (lf 105565801316524) (lf 105565801316524)) (node (lf 15772475619) (lf 1130512369530224682) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 130853695766576) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3424627) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 136352327729216) (lf 11611185315) (lf 11611185315)) (node (lf 127008023060679) (lf 8855464093750886432854) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574827) (lf 104462731952136) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887652990688889487364) (lf 16644104312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 1035922479140782124) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695943) (lf 134699301978120) (lf 1695943) (lf 1695943)) (node (lf 8121147447) (lf 130851816718356) (lf 8121147447) (lf 8121147447))) (node (node (lf 3556941829) (lf 100065759117336) (lf 3556941829) (lf 3556941829)) (node (lf 3691405347) (lf 119858981716022) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882121) (lf 1130494776672829472) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 107763145932836) (lf 3260681) (lf 3260681))) (node (node (lf 1270046982769172490) (lf 8855473066865280729112) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 105565935485086) (lf 15033417786) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808365607) (lf 1130522265537675312) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162431) (lf 118760409858116) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 131955757547606) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477229061188648968) (lf 1080992568060018794) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131407411994831) (lf 82472767504396) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433745) (lf 1035927978913873974) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1053962171115716652) (lf 7449485359) (lf 7449485359)) (node (lf 16175079569) (lf 1130512367516958732) (lf 16175079569) (lf 16175079569)) (node (lf 25233924214) (lf 91269531746326) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279848181766) (lf 8486276976612030644248) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996881045) (lf 7896107283534492270646) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570696) (lf 1130500274499485732) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3211543) (lf 107763280150566) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 128654404042796) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231151776) (lf 9150548936441364922432) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 127008828350631) (lf 16846274670) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293511) (lf 891817186132803646) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 1035911486239457304) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 126459138850916) (lf 11879637129) (lf 11879637129)) (node (lf 1646729) (lf 1053967665586847844) (lf 1646729) (lf 1646729)) (node (lf 16175177905) (lf 108861046964236) (lf 16175177905) (lf 16175177905))) (node (node (lf 2214731785) (lf 1035937874518523976) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 7379517383576880857140) (lf 16040583343) (lf 16040583343)) (node (lf 680005) (lf 1130534358286712852) (lf 680005) (lf 680005)) (node (lf 1153058959936815292) (lf 7969885235038023893014) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 18143619768341) (lf 1026904284635545624) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 8486529194683838267446) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821465) (lf 16443031590) (lf 17248821465) (lf 17248821465)) (node (lf 3227941) (lf 7010555475006696325162) (lf 3227941) (lf 3227941))) (node (node (lf 123705863954585) (lf 12080627764) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 1008923977697640520) (lf 13624729795) (lf 13624729795)) (node (lf 2040049) (lf 138001997611078) (lf 2040049) (lf 2040049)) (lf 3211615)))) (node (node (node (node (lf 548875) (lf 3539307) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 15704342586) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 1053952272424058952) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177963) (lf 90169080578056) (lf 16175177963) (lf 16175177963))) (node (node (lf 7379382255801213173892) (lf 1835147) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981860438154) (lf 819749694074175532) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1941701) (lf 1130500272620437512) (lf 1941701) (lf 1941701)) (node (lf 2056371) (lf 720657310548230164) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 14630871166) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 8412679166894570913844) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415255) (lf 1130496975293464602) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 7969849211738563002400) (lf 3318163) (lf 3318163))) (node (node (lf 88520954912905) (lf 963853891597418520) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956091) (lf 1035937872303685690) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442787) (lf 138000118562858) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 8781505959779352690736) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 15034024008) (lf 12148121765) (lf 12148121765)) (node (lf 8486430125394151096454) (lf 1035945570495938646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897103) (lf 118756383326216) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 774698310208405636) (lf 1032203) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511117) (lf 7379562415175108132908) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 1130485979237498892) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 882786897133862932) (lf 7986798679) (lf 7986798679))) (node (node (lf 83572884127876) (lf 117657945423896) (lf 83572884127876) (lf 83572884127876)) (node (lf 12148170899) (lf 1080963973643714614) (lf 12148170899) (lf 12148170899)) (node (lf 5973286937) (lf 16442982432) (lf 5973286937) (lf 5973286937)) (node (lf 3195149) (lf 130852890460196) (lf 3195149) (lf 3195149))) (node (node (lf 119857371897994) (lf 9150666008041444212760) (lf 119857371897994) (lf 119857371897994)) (node (lf 35738356162593) (lf 126452293746746) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219142) (lf 16443228222) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3350935) (lf 118760544075846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 83571943604235) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 15302606948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 136354072608888) (lf 14564270279) (lf 14564270279)) (node (lf 8855513644349823500462) (lf 90169349013516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695883) (lf 14630838330) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1117015864433901612) (lf 4228243495) (lf 4228243495)) (node (lf 680003) (lf 1130534357749841932) (lf 680003) (lf 680003)) (node (lf 1153058410315284696) (lf 104463671476246) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 118207768879251) (lf 7379508360984463310872) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 9150485880549023481910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9150593986187843141784) (lf 1130507971080994852) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3326231) (lf 11140841510) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 100067638165556) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 119859653361728) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1130514569895690302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490121) (lf 7453376426261984362564) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1237127) (lf 83571944439832) (lf 1237127) (lf 1237127)) (node (lf 1450149) (lf 15301853284) (lf 1450149) (lf 1450149)) (node (lf 12175328513094792527882) (lf 1117019159881777254) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 130851279847436) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 109960223506504) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446959) (lf 8412535051706494795828) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973254165) (lf 1130494776001740822) (lf 5973254165) (lf 5973254165)) (node (lf 1720444884563509310) (lf 7453205266386399789082) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48930482233367) (lf 7896071238244798824472) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986125593821334) (lf 8855473083357955145782) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859683) (lf 1130511269750145062) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 107763548586026) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454609) (lf 117659958689846) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 8855401035659521736776) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 1130534361910591562) (lf 1925227) (lf 1925227)) (lf 3342687)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1026940576170016854) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177957) (lf 7453232278088559411208) (lf 16175177957) (lf 16175177957))) (node (node (lf 614411) (lf 15435874311) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 8486322023603420708908) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1130507969201946632) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 7453232284685629177876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 1080989262411497483) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 1117012566435889204) (lf 16174686353) (lf 16174686353)) (node (lf 1108004270019068054) (lf 1130511268944838682) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3449251) (lf 91270471270436) (lf 3449251) (lf 3449251))) (node (node (lf 720660063086346376) (lf 1035951069798907928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 119861129429050) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542276) (lf 1103486374122078256) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359031) (lf 8781623053369664536624) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 131954818023496) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 136354476015736) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 7305766411889671651336) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 1053936880133685292) (lf 385041) (lf 385041)) (node (lf 8707655931444491223180) (lf 1008916279237083180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16175079631) (lf 1130494775330652172) (lf 16175079631) (lf 16175079631)) (node (lf 16712130775) (lf 8781559987581718446100) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966248267908) (lf 126454038577176) (lf 98966248267908) (lf 98966248267908)) (node (lf 29140480991253) (lf 7896071254737473241142) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509769) (lf 1130512368859136032) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326221) (lf 8781505953182282924068) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 11543199788) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 136347898544186) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911075) (lf 16845946950) (lf 16040911075) (lf 16040911075)) (node (lf 3473729) (lf 13556760650) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 10200743947) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 16644784248) (lf 12282355879) (lf 12282355879)) (node (lf 13490512009) (lf 126458870612070) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 91268860657676) (lf 1974385) (lf 1974385))) (node (node (lf 1433759) (lf 131948912001031) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 8855473077860397006892) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1103473178103300116) (lf 14698602707) (lf 14698602707)) (node (lf 2056429) (lf 118757322850326) (lf 2056429) (lf 2056429))) (node (node (lf 118209782145171) (lf 819738698957897752) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 8855401025763917086774) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453651968154) (lf 1130512369127571492) (lf 137453651968154) (lf 137453651968154)) (node (lf 3244315) (lf 8781505954281794551846) (lf 3244315) (lf 3244315))) (node (node (lf 855771900802187414) (lf 117659824472116) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5033746499) (lf 8634112159970596012096) (lf 5033746499) (lf 5033746499)) (node (lf 1892581) (lf 1103490773510832196) (lf 1892581) (lf 1892581)) (lf 3260747))) (node (node (node (lf 13745036271621) (lf 12080701492) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 15436071014) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 1103458883646619656) (lf 15772278987) (lf 15772278987)) (node (lf 679987) (lf 8781505939988143390732) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 1035945571099918422) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 900818886352912436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 16442900502) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248952545) (lf 7453277323980437848090) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945329673) (lf 864774699795087384) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 1116992771602710582) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 1130522264866586662) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 7231979454286396899370) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079184) (lf 126456051843126) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530236715075) (lf 1080983770759037000) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545428901930) (lf 76974940848136) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1035951073959657558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 96766150443016) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 15704342535) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458404) (lf 819749698637578284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 1103492968507588616) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1117024658312331376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 1035926878798266420) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 137999044821018) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707))) (node (node (lf 972865490711117960) (lf 123155503890456) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691372703) (lf 128657491050554) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789637) (lf 1103490772168654896) (lf 15369789637) (lf 15369789637)) (node (lf 3391803) (lf 118760007204926) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 15034138710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 125358956331108) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324271) (lf 7453376393276635529224) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81605370723245044590002182) (lf 864791188308672523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 900814491930394668) (lf 1433647) (lf 1433647)) (node (lf 1843345) (lf 16845471756) (lf 1843345) (lf 1843345)) (node (lf 16577650871) (lf 7453178242589612261398) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 10201579544) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 8486367065097252634678) (lf 169328347742228) (lf 169328347742228)) (node (lf 136903762043033) (lf 1130534359092019232) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260687) (lf 7453250308979743342630) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 14631141420) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 900825487046672448) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040911015) (lf 16846094424) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 7305793463174249873470) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 900803493189845003) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 15705309290) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 136354475262072) (lf 14564270277) (lf 14564270277)) (node (lf 1974511) (lf 96766418878476) (lf 1974511) (lf 1974511))) (node (node (lf 1187857) (lf 1035933476740448320) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 9150666019036560490540) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 16442884116) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 7453340372176197894166) (lf 2105533) (lf 2105533))) (node (node (lf 7896026202252887867526) (lf 8855256894083166552088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578646) (lf 119858982273078) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1576312102153994270) (lf 137999715909668) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3211553) (lf 7969885243834116915238) (lf 3211553) (lf 3211553))) (node (node (lf 10625612834976808763408) (lf 126455917625396) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13356277955) (lf 1053947874377547840) (lf 13356277955) (lf 13356277955)) (node (lf 1892553) (lf 138001863393348) (lf 1892553) (lf 1892553)) (lf 3490133))) (node (node (node (lf 9740205138888510980100) (lf 12214919222) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884532267570048622602) (lf 136355548954736) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509461699) (lf 1130491476527284232) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007251) (lf 7231799298206673846292) (lf 2007251) (lf 2007251))) (node (node (lf 1450129) (lf 117656804900950) (lf 1450129) (lf 1450129)) (node (lf 11216124835161333678096) (lf 1080962874132086836) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 1130512368188047382) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7453232291282698944544) (lf 3162371) (lf 3162371))) (node (node (lf 10330573015638421454856) (lf 9150485864056349065240) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1414162721943142426) (lf 1026926274868150330) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 16443064362) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 107763951239216) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 12214845494) (lf 2617548835) (lf 2617548835)) (node (lf 6778560517) (lf 123158725115976) (lf 6778560517) (lf 6778560517)) (node (lf 131407411962059) (lf 666607517949919240) (lf 131407411962059) (lf 131407411962059)) (lf 3359079))))) (node (node (node (node (node (lf 286727) (lf 3391851) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 1835066) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 1035937873914544200) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234301610) (lf 7453178234893030866952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490004101) (lf 1785991) (lf 13490004101) (lf 13490004101)) (node (lf 129204361715875) (lf 7379508371979579588652) (lf 129204361715875) (lf 129204361715875)) (node (lf 1941707) (lf 1103475376321282056) (lf 1941707) (lf 1941707)) (node (lf 2023603) (lf 87970862596116) (lf 2023603) (lf 2023603))) (node (node (lf 3422740499) (lf 128657491288170) (lf 3422740499) (lf 3422740499)) (node (lf 12953460909) (lf 7896107282434980642868) (lf 12953460909) (lf 12953460909)) (node (lf 119311441748119) (lf 1130491477735243802) (lf 119311441748119) (lf 119311441748119)) (node (lf 3252619) (lf 118757993938976) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929289) (lf 8634040080386325397528) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 105561572507706) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1130514568553513002) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 7231979457584931782704) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 12885934144) (lf 12148056227) (lf 12148056227)) (node (lf 118211393151171) (lf 1026938371241181270) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129856929871) (lf 107761266884616) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1206988890464952330) (lf 16643981323) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 95119232770189) (lf 1053936877918699564) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958095) (lf 137997836861448) (lf 1958095) (lf 1958095)) (node (lf 8523800679) (lf 7453340371076686266388) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190675) (lf 10201022488) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405331) (lf 1026920777309962294) (lf 3691405331) (lf 3691405331)) (node (lf 48934106505241) (lf 1130496975696117792) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 108862657576996) (lf 3293449) (lf 3293449))) (node (node (lf 10404224882845061103626) (lf 9150620972045170425880) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864796144030826654) (lf 1053967664244621370) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 56631493189671) (lf 138000521216048) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211583) (lf 13154107460) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 136353804124246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 1117021365079048298) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994799) (lf 7453160222693544607756) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695889) (lf 1080963973643681803) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 119858311184428) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069697294480) (lf 1130514566540247052) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 206716307161176) (lf 93468555034646) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517546408279781031942) (lf 8855211858086892765208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098981675319574692) (lf 8486403093894271664182) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008925627905540248) (lf 16443015204) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227927) (lf 108862791794726) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 131952938975276) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595480224) (lf 963875881829974080) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941383) (lf 1103489673596534846) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 8781541996272953114686) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 1053925885017407512) (lf 319495) (lf 319495)) (node (lf 1450151) (lf 128658162139236) (lf 1450151) (lf 1450151)) (node (lf 14564270217) (lf 1080989263351119972) (lf 14564270217) (lf 14564270217)) (node (lf 2105585) (lf 111060070252556) (lf 2105585) (lf 2105585))) (node (node (lf 3288473609) (lf 1053952273028038728) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 7896026217641687826484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 679957) (lf 1130488178931875862) (lf 679957) (lf 679957)) (node (lf 69826438225983) (lf 891795195900248086) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13745439023113) (lf 1116976278525132824) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 8634103147273783115830) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272225) (lf 16845684774) (lf 15101272225) (lf 15101272225)) (node (lf 3326245) (lf 7453277332776530870314) (lf 3326245) (lf 3326245))) (node (node (lf 123708011454623) (lf 12214288438) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 8412679177889687191624) (lf 14161600707) (lf 14161600707)) (node (lf 1974473) (lf 1130534361642156102) (lf 1974473) (lf 1974473)) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 16107044922) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 9150666034429723279432) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726117) (lf 91268592222216) (lf 15906726117) (lf 15906726117))) (node (node (lf 106507) (lf 15301640199) (lf 106507) (lf 106507)) (node (lf 1053936882281627786) (lf 7084369473998944649260) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1613965) (lf 16442785800) (lf 1613965) (lf 1613965)) (node (lf 1859795) (lf 90169885884436) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 126458870685798) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 8855401024664405458996) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 1130500273828397082) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 7969876233336327274528) (lf 3326211) (lf 3326211))) (node (node (lf 119307817394325) (lf 123159933288472) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356211743) (lf 1080973869248479290) (lf 35738356211743) (lf 35738356211743)) (node (lf 8634112179769926238370) (lf 1130534359763107882) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 7305793455477668479024) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 125357748158536) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 9150639020528540401750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856897071) (lf 9127575560) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 139275) (lf 1138814) (lf 139275) (lf 139275)) (node (lf 103915460010125) (lf 8486367059599694495788) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843407) (lf 1130488178260787212) (lf 1843407) (lf 1843407)) (node (lf 7986798647) (lf 7969885233938512265236) (lf 7986798647) (lf 7986798647))) (node (node (lf 98966248267922) (lf 14630977560) (lf 98966248267922) (lf 98966248267922)) (node (lf 12282388643) (lf 1116992771199549494) (lf 12282388643) (lf 12282388643)) (node (lf 8120901657) (lf 16845635616) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 7231979450987862016036) (lf 3244301) (lf 3244301))) (node (node (lf 119857170497674) (lf 1116976278928293912) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926223028272) (lf 1080992560946430010) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 16845881406) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375425) (lf 13288325190) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 117656804573195) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 15436824678) (lf 11745419427) (lf 11745419427)) (node (lf 1646791) (lf 125359358984292) (lf 1646791) (lf 1646791)) (node (lf 1080995317913600174) (lf 7010501415318493364236) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1302663) (lf 14630871098) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 8634103141776224976940) (lf 7449468967) (lf 7449468967)) (node (lf 679955) (lf 1130485979774369812) (lf 679955) (lf 679955)) (node (lf 2056427) (lf 107762206408726) (lf 2056427) (lf 2056427))) (node (node (lf 100615985504407) (lf 7896017195049270280216) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098981675319459988) (lf 900819989488533558) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1117015867454455960) (lf 1103489671851704356) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3490073) (lf 130853024677926) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 12080070708) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 123158188245056) (lf 4765294659) (lf 4765294659)) (node (lf 16175128805) (lf 1130522266477199422) (lf 16175128805) (lf 16175128805)) (node (lf 3162443) (lf 7969885260326791331908) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 11543085067) (lf 1368199) (lf 1368199)) (node (lf 1351817) (lf 128658296356966) (lf 1351817) (lf 1351817)) (node (lf 1486246156383641610) (lf 9150666053121420951658) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 974899) (lf 7231979437793722482700) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 119861129830486) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 8855256909476329340980) (lf 62126769446957) (lf 62126769446957)) (node (lf 565269) (lf 1130496975025029142) (lf 565269) (lf 565269)) (node (lf 17249018097) (lf 91269800181786) (lf 17249018097) (lf 17249018097))) (node (node (lf 48929945346057) (lf 8412580072309605793816) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220062870) (lf 1035927978309894198) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6913040483) (lf 1130512369261789222) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 111062083518506) (lf 3260711) (lf 3260711))) (node (node (lf 864779649745617040) (lf 14631223350) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8338874188302428700867) (lf 9150548940839411433544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 1103512765085892696) (lf 61030076604459) (lf 61030076604459)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 117660629778496) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 1053962173934288982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974509) (lf 7969741112153366380552) (lf 1974509) (lf 1974509))) (node (node (lf 1155211) (lf 15436144742) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 8633895976193365557292) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1103489669972656136) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 96766955749396) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 125353386295396) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 1117015864970772532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076770979996205891734) (lf 1130512368456482842) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 7453232293481722200100) (lf 3482023) (lf 3482023))) (node (node (lf 972865490711134356) (lf 1053965468308422680) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 96111964126363120197550110) (lf 117656200593466) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542244) (lf 1130507971886301232) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424567) (lf 107764890763326) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 136352864600136) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 15034171518) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 7969849198544423469064) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647185) (lf 1116987274916986924) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 8486403088396713525292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843401) (lf 1130496974353940492) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 972858889681436692) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 128653061865496) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 981890284097372214) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930391) (lf 1130514567882424352) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 7453367401470543560740) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 105564659515436) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421873) (lf 7896107289032050409536) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007367) (lf 16443326538) (lf 15504007367) (lf 15504007367)) (node (lf 3522881) (lf 130855440597066) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 10201686040) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 1785982) (lf 15503581351) (lf 15503581351)) (node (lf 14564270277) (lf 1080992568462671978) (lf 14564270277) (lf 14564270277)) (node (lf 24696987758) (lf 7453232280287582666764) (lf 24696987758) (lf 24696987758))) (node (node (lf 1695903) (lf 136348770959418) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 1035922480751755308) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 1130494775867523092) (lf 14430134467) (lf 14430134467)) (node (lf 2056381) (lf 10067099670) (lf 2056381) (lf 2056381))) (node (node (lf 118209782210711) (lf 7084369463003828371480) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 9150548930943806783542) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 1103492970386636836) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277083) (lf 7305793449980110340134) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 14631206964) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 8855473088855513284672) (lf 5570617411) (lf 5570617411)) (node (lf 16712081639) (lf 1130514570298343492) (lf 16712081639) (lf 16712081639)) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 12080021515) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831877675) (lf 131957099724906) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698504387) (lf 1130480481410842632) (lf 14698504387) (lf 14698504387)) (node (lf 1666396739890462770) (lf 7453367388276404027404) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187977) (lf 1035945571368353878) (lf 1187977) (lf 1187977)) (node (lf 11216124835161333678124) (lf 963869282075623476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232775720983) (lf 16845553686) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248952513) (lf 111061009776666) (lf 17248952513) (lf 17248952513))) (node (node (lf 48930482233353) (lf 7896107267041817853976) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414164371814629418) (lf 900825483422728250) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913024067) (lf 137999850127398) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 8781505956480817807402) (lf 3195179) (lf 3195179))) (node (node (lf 8265006124671624741008) (lf 128655075131446) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6778560579) (lf 119860190232648) (lf 6778560579) (lf 6778560579)) (node (lf 1630361895557480490) (lf 7453115184498247565320) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (node (lf 113812943986883) (lf 1053965472469172310) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941677) (lf 7231916385199915925512) (lf 1941677) (lf 1941677))) (node (node (lf 1155085) (lf 16107044875) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 864785690750566444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 1130514566271811592) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 111060607123476) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220629) (lf 136348771008632) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1080962875072053300) (lf 3557187619) (lf 3557187619)) (node (lf 5973401673) (lf 1130534358689366042) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 7010555471708161441828) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 8486529178191163850776) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 14630764602) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369543845) (lf 1130512369932877872) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 130854635290686) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (node (lf 1477229061188665412) (lf 1053968771272491110) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 110620845065368920025317422) (lf 972852292611670024) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 900819990092513334) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 9150548925446248644652) (lf 3288719403) (lf 3288719403)) (node (lf 1974417) (lf 1130507969470382092) (lf 1974417) (lf 1974417)) (node (lf 1117028512710705334) (lf 87970996813846) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47832447049751) (lf 7379472332187444281368) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995749) (lf 8633941017687197483062) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930377) (lf 1130494776941264932) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 96768163708966) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 15033794604) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 8412679173491640680512) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577781959) (lf 2007134) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 7969876249829001691198) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 963853892201398296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 16107962480) (lf 11879637157) (lf 11879637157)) (node (lf 13490495625) (lf 8855473108646722584676) (lf 13490495625) (lf 13490495625)) (node (lf 16175194289) (lf 7010555458514021908492) (lf 16175194289) (lf 16175194289))) (node (node (lf 1140957193) (lf 105561572507659) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1116987274044571692) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 16845537300) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007277) (lf 7969849206241004863510) (lf 2007277) (lf 2007277))) (node (node (lf 7896026205551489900678) (lf 819738703521300504) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512780695877238806) (lf 1026943872557416502) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1576329145188204574) (lf 1130534359360454692) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3244321) (lf 7969903258232626429990) (lf 3244321) (lf 3244321))) (node (node (lf 1297054836638023696) (lf 128654940913716) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13624713411) (lf 1080969472141819968) (lf 13624713411) (lf 13624713411)) (node (lf 1974501) (lf 1103512763743715396) (lf 1974501) (lf 1974501)) (lf 3359063))) (node (node (node (lf 9740205143286557491204) (lf 475147) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884532267569981440010) (lf 16107159664) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 1103472077786349576) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007219) (lf 7969669061156398088212) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 15034171527) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 98964502691892) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 1130514567211335702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 104464342564896) (lf 3187075) (lf 3187075))) (node (node (lf 10330573015638421438472) (lf 900803496814116888) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953559221) (lf 1035933474257109050) (lf 12953559221) (lf 12953559221)) (node (lf 15772459235) (lf 16845717546) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 108863462883376) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 12885426234) (lf 2885984291) (lf 2885984291)) (node (lf 11953940559313576148996) (lf 9150611991234194735176) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407411962027) (lf 82472499068936) (lf 131407411962027) (lf 131407411962027)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p35093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17346e28d93058a1b5c36a8d6101ee43e413782b31a8207f412387690dfe1e0c87e8cb701c60a6c17c50fd812e012c05650fb9386277410e8a64a1f31b3c53790f78c4a29d285cc6d1188102c645990e51b8a364c16284352172429c84380b1196e35846c280e3093e43d42328c88a1eb00dc862807d048e1c7c00986ff0f7a1062058d0b9214e10d445986810d1217346e28d93058a1b3c0588465097243d414b8ad315ab2b5c3128ad4a1eb439465a8cc518ee431c24f90c48163039c07180b118ed42e621a88b30d021a242e68d931b8a11948778489058a1b4436790f32172039c8788c9ea1e7126c24f8de2a173439436886cf217243c46f150b9a1e6431c3b890c50e1a327c3e290b8a1e71b443678d7121e317bc61f50c58ed21dc437f870d0e3e1f1486250ef916643a48728dc51b260b146b08d851912127c07384891b0e0f5420c87bd0f8a1bfc386871f0ee201f40018246a1db1db40e0870721d71cec05e50e9812e1b3c16e828d054e09ca862d0c500f9439e41587c0a1cb019c0348d6ea1c3091c6edc1fb052102c66e080b1058a376c6b390c78402091a6edc0b701621dc438687c51b6a10d420c841b079e13d422d84631bb542e61ea8418a1671194046446f8bde11ba6d0c6d70da61a34340836d07960e8245cc3d509fa107245acda12056367a0d8c099036122ce17088b303660ea41b181b320f6431a459cdc521c242cc853908705c201bc85c81cd074a0ea41b182591b2632f41d58297000e125445980fb01b522ce36788b9116a18d445950b985c21b5c36983cb07420e941a8836303a2364c0498cf704d242e2003c093052e038c00350e3a0563792870d0b3214e421c6bf50df8e8e050286ec4a11b19436e03c800102810bee17d80bca1b3028417a90d78e5a435641e8784a1a70274868c4a301b5433e86580bca19b20ac3a34bd78d9e2f7c5ed863517ad432e3a390c990561cea85ccc9100ca0b140738d2f1a2242e40b581050e7a405c0a050b384c642ca17dc73f05f61e263868788a18f431c68e81c519cd431e0de81c11a0543160028418800f0b1436886cf05ea41cc3c1800700ca01a437f8cef19fa1dd4815827b0bde33fa861c09101263432860c09720d542fe3e8846ca17b20ec3a150b39a9242cc6c950bb80ca426a85ac065007603940b5906f80f202f4837871ea16737141708097216635fc36b86d505660a5485a50b999ee370403284a1017942d685a84891b7142de4088756a16b1b4436785ef158935466a88c8108723552859c6cf041a0a42858c5a3083942be288815aa15b0b0403380bd20e61cec1d5870707421db41a88244a117422c3b450ab90761da2854c83d0ea5429e36b86d50d9e0adc15d809b05ba42961038290a14720ec3de50a1907a1ce284fc1cd05ae0eec1d250658d1a1a04036806f06da419284ec6ff0e3e01e284dc0bd0eb71cdc37f875b03bd42660e88798a12f0154056509582160562849c749212320443b7508f828201e4846c743211720ec38f508990862082843c6cf20fb026c83e508589123332841c70d0ee142064228807907e201a83fc771017a1c3439f41b18da206c283ec2dd051941ee3689079813206b283bc099036141d610082448363044c0d8507385ea41c605e878320df20ec39b506d84da0f2a835c053015941a636886cf093a1264833cde7205637b2832c0cf01a20ea2831c0c3103703141d447178e2e206a830c3cb0749414634f90510dd53f8611990288f331b4404c81b087471a7c7f043a1874603541d0471b8e361e62820d0410f351c6638c8836a0bf411c828d051108141760a8836ca0b71a8436146ed8d3e1bb281cd0390f35416618e90578d8e415619c9053905e1e3641f878ca09b1a6c826471590621c543d983aea0a31c7441686c6a09f0ba41d744ff8d5a104c27f504d86520d22825c6b72075412634f86c6a08f1aac376504587620d743d7c7af0f2b210c3ca478f8f1e0ec438a87b2a0872104820c8430f1540fe18d8338a07b04f41ae503b8de61b3634b86cc904b209433b474f8e321d3a81cc84310591f7e42187dea06f40cc34a503590661e3a819c02d005e163a818c2dd051140be4208843102940b6355839106b540ae04e84a907ca120a814c69b06fe0d1a813c181204b042c095502385f240863b4901f90761e0a3d2c83b0f4940761c086e4a037031c06b81f0a03301ac079818d01191f0e3e1901790221d2280ac0710952404e21685b70b7e1a52105c0cd01a600ca104c20904161a52289c6b90a2601c4254842ca02301c4254842aa01f01ac07d819308c60232806c0f30396061c0f744df8222137a805c6830d1e1452804c0f30396061c0f85007831e153a802c18103f3042c09641f383f2030c0f9500381aa07d2800c6cf17610efe1df8fff81f20c5a7fec2d90ca1146628c86850a253fee2b486e49ff312947fbc071088e0f74216423b894a08ea7fac06b01ee116c0464ff3894a1144215423b88a2131a115c4d709b21a4c33e8347047608ac0194ff1841a0a227f7c6c50b2e3fb64178feb907e1fca7f4c68b0cfa3f9e30f86e49fcb1a4c342825906d912ce25984c301b53f8e34f85cd0c423f8636286eb105a3f7e42188409fbb1a9436346298c4e18a405e4fdb85de196a7ecc32307120dda7ebc20d05b609727eac2ef0539) (ReplayFast.packedGroup 6 0x19c832836d1b420e8483182f70196036416e8d412056120c00f802f079a0f7c84c8cbd19fa33ec677849f0b56431c3b8870d0f8a106421a8439086e31e46808193011932f636786d120560eac6bf8db51a22127c0de8007091232f26a0c6ff1b71346e19b904106f11e6e421879a998f035c1d445a58da21b3c81585a497af03a40738c7c97ab1b3c5ea8bd70c562f72662d0530d8931ee0e8907a988f06dc0de8d06958f1ddc86a82f88dff02c467b88b3016236840e686ff037a41ec68846ff916602c46d082f705ba032c340868d06da0e841d590630dfe371424d80951b261b44367868b1afe17bc0038cbd1b822b1c0738c910096403c6de851517e713dc60b4ac7840242b41498295212e3522482c04d20311fce01c80788e5b06f483d8d0a8e27415436242f78d1a1a040e6836d075102c64598dc501620bdc6a08db50b56359a17bc2f70dfd1c4641e872c8e0f41c417c4703891232d237fc8b31acd0bde0e981b101620bdc38390c30da21b3c37f902b1b711bfe6e285ab0402019c6c982c51bc61c44389827b0eea1ddc37f87030f061dac83a835107420eac17a80e30b491c4e6e286d10c6a12248538ac68e2337142d58d93052e16962448cc489c31b443678d0b1a3216ac8158d1685ef1c1c0e981b1218602c42d18d931166371424d85ef09c2342c03385ab1a2e0bdc14a8d0904de31ec073806d089e12947fc842d086234541e6850b007a346c236843d0fae01f4388872885ef074c0d885ab1a2e080403382c50d9e09ec3ba87770dfe1c0c3c1876b20ea0d441d083ab05ee0bd431580e715b6418463d44e19b8a1c1c0e980b1116613840d890c30bde35dc24d85a30da21b3c0e08c490c5631142ef85e718722fcc2d28d6f1ff20fe46b645a58da21b3c5f983d5082611c43e887030fca1572270cdc50e0e17bc0e981b1218602c46c983870b4a138438982950da21b3c624862b188a17942ef8c471872165c376871d9fbe1fc2389c20100ce17bc16286d10d9e09ec3ba87770dfe1c0c3c1876b20ea0d441d083ab05ee18ac62445a98cee42243f844e1816237142d585a50b521c1c2f7849b03a606c48618d930da21b3c0e08c49173a18ac1ba8c450bca177c2f38c4718722fcc48280e709c22b146638c9089c30a542cb87f10fe61c7438988210f9219dc2708442920b080485682951fdd1c1e0e981b1218602c46e28d93058a22cc36886cf1ac2343403385ab1b0a40ac85c8d871b1a126c0e080bd0e6e1ce439d86ff0e061c1c3c187d10eda2414122835107420eac17e862b0c463122482c6cf0da216ac6c2902b1b0e126c85740b183a606c46e28d93058a22cc36886cf016240ac4828d411ac236346868d870942025485c80671b1a070487a80bd20e61cec1d5870707421db41a8824aa17301b406e80e901ce038c6938c89217232da87acd8d03820254033829321ea02f406e80e701c6322487e8cb6a1eb025403387390e761c0c38387d10eda091c857c01308d53506367809b05ba0a346a0906188aa331e85381d300da1b5c36a86d3009603ac137808d0566061c16e9060920b074c05881b11b8a364c16288b3215e331c2f790f11a1624146bb50f18126019c10090c704f643b63b590e9907a1dda482cdc51166364c05881d3215e331c2f7849b04ea024c16286d70daa1b4436781c1120a2b14159826f21d202f439d87071ace1db486350e981ce3242663c09303a61b3c368902b036201b468c8d711bd6070410084a1215a037407480e701c634dc64f8cc72173061c0258451011942be04986cf0da240ac0d882c505260a5414b90af05e242e468c8d711bd6070403390c7094241fa864d0c90ed942e636886cf0bde241424d85ef2172024c876809721d21c1c3b690c7217f42fc69f50e9812e1cec05e81c11a1242fe02a8768a173024c6658d7700ce431c247876b1bba1c0c1e890bea15f42bc2f790b8a1cb019c86350b98da21b3c85c85d9187d42e636886cf188942be14b829505261b3c368902b198e356402a8dd7812e1da607880ac816337146c988b30d121a042e680b10ed242bc85c8295091243942f782771bc635645c6826f193e123c21c8dd6a1cb1b443678c3ea1731da487490af012622cc87286810d1217346e28d93058a122487a90f11ae20804863876b0e061ddc13d90b90da243fe3128c42a1e31b4436790f0a1eb1b5c36a827505660b1436886cf0caa09bc8788d71193e431c0739022a1d322cc34086890b9a43a2857c7691166439434086890b9a074c0d88dc51b260b1436890a7215e440487a8093196a32bc65890c701d206d483f50af8162074c6c98dc5215e43fc880c4a1093e3792857c06d0d161a0406e80e701c631dc0c3808d2012006c2b390aea1ff429c3b488b30d021a242e68d931b8a43940e981b1058a1b4487690f5852e2b0a876c093196a32bc66590ed218d43a63688ac28ed322cc87281d3036237146c982c50ed235046b08d851912127c07390e9196e00dc87a843b1b1643fc07d9100a1ff32dc68690c321fe349a880c1d30312159c0f850ff836a43e605e80a321df1cdc41d872aa1d31da44598d41191236148778439091e360a6a0c6cf01360b7414690e9214d1da605881d300da1b5c36986cf0ed2026c16e828d05220e94853801d01d602340c383ca8ed322cc87286810d12)) (q (ReplayFast.packedGroup 6 0x105a881ccad00c607441a88205216245148818d7ea163035c06a80cf01921b443678dcd2056120c6e58031079a13f4858825ca207024c65681c903660b2485a8d2e840b45140cf81ad040a22e62f78d7e840b0d446568063220608142d188b91b8a17246da420581ae035406786cf04ba194c1028d5ea20702548a28cad039207440d980d701aa1b3c8868653012a451403185a3117217246e58d3522063612886cdd31a7a363c881c2c9216933a621c8418995b06c467b48cb81ae035436788bd8b7a194a314c1c903a206c40d980d500c6232c3148ce919f2340c07282cd22b622f465680bd0e7620ac3b680d501921b3c83a82451bb633ba45ec1b103a218a467c82cd039233a407288cb0d1a1a0411f8371033e06b403186d70da60f1c67983ad117a4432314c1c900e618a488180e517ae34aa881c8cb039206c40d980c90da24584166908f225e05ac8818cd0a2bb035406486cf20ea09146ed8d26a11f018c86d87eb0ee209140078003211d18a646581c90366035406480630d9e4584166915d0c5234ec0b590db0fd61dc483a82451bb6363286dc0630e4e1d2c86d515da2c20b3446581c90366035403180e501be32c4884914f19a2349c0b3810120ea424c0a04629a2c20b3446581b301ae035403186cf0c52204439e876f048a092c00585a3017a194c464c4a120d118a68b082cd119606c40e8868d0d0208fc1b8819f035a07240d980d701aa018c367915d22ca23248b3830b0c9e2dcc69e86230c524326864824aa2cf2cc43cc8a9d04ee349a8b2c1c901ae035436786e722c743d469e5161919607440e481b30192018c36891051a6203940b58ccf80f21c7c41d8743199d457e3688b5d071a2c928aec74919c1456637383988f5720443d54ce18366032403186d102d6333e0a080ff035d232e670819f035a07240e881b100c61b5c3698ce919f203941668ccf078e45641d6910d11960e5446f510d8362072467481d119f20eb4681915b0366035405e90730e6e0a4c41d87990f0633bc17e82770caa44345c3509da13a1cda667c1b11a06456c0e88cf9059a072467480e50366018c06a8cad017a1cdc41d871f2212333c01c817100f132b6049808f19de453c656515b8da21b3c24c849d19fe40ac67e4ce18392074406a80c900c61b443678357220a34c4072816b00f21c7c41d87370e8633841638d81220f0a4401681ae99c307440e48d3102d603946e881b300c61b44367910719c204040a184fd1b9640ac6e68095093202f2883c0c9220d45666cb835719e5455e8668754a143005405e90a10e0145563f5877ca14b074c1b44d458d9e35146bd809b2149454e8a98d1ea283081c8a0515386e6363a8a8c2d31ac11f1e3d687c6a29f025c36782a50519453616c90f4a1df43bc05e514b8e7202f28a4c0e5221634928a3cd7b06e6365a8a2c09b224d450e89483b4a2831b3c04d82a1051d44be0b3912e9a031fcc0ee4c7998f2340289fc38d1411348e07280df1a56348c8958cb0a27b1cb4397513b820a050289cc2d7074944de0498278a26b0e341d751278d9e449a899c8450f3b20fc3ce513190221dea897c17119d144b6050877d0fd61cca895c09701de0aac84b512990621eca893c20d05b60a42892c9df2243048c49b511f88723452889c7eb0e1544360d886cf01ae193c68186e71a0934e628d81890a2131e669c8ce902ee31e269cc16f02da31f2680cd011a7205ac65150f58cc2193a38cc7190fb920c64198830a0471cfc05e47d9907e1f6280fc31d067140061488d808eeb1dd480f82f4975f1b3c5d78b8098f703a48114baf8d9e2ebc1c4839517b92ebe3678b71071a2cfa0d6c68d0d021b3c886900118f606b48808d110362444c0e883a506da0c4c12c8baf1756192c87a41ada21a06b468848d384be0da20d6d0010d1a1a0436781b106d62cac0d6911f170106b636788d30da21b5c36981ac98f7443463d91211a21448e8298336a24306c480086d70d1a1a0436986cf07860dac5c08b2b223f0e446d7511d85fa1954324511b83a60db2886cc7b221a36ba88cc31d066d445e2d28dcca22b373424d8dd28f3302643678798a2274404888c1d107511e66147828d005a03543cc510f8d3e1b12886cd11070e1b3c886839507122f7436b86d322160f12886c1b1070e44341c681b101321b5c368868d0d021b4c367836b167e06b61e281c90359443634686810d9e0dac5b8510b839241ea0d8c1cf0361442604c91078da2440a882c0990da200e46709103821a06ba63dcc7b1a21440617282d7000d43d63158dc4a1730c8c1ca8378908303b486046ed9086210437650ad9a1a17bc68c50a785d2001c844c2e5211142662dd8652a113129c3679018a0e3129c06d506b857e0b046b046ff893a126437f506181d643f282ac0c3019241aa80cc6530bb2193a68dc31d1a35311e6238ce7036a33a26f1c27b017a42843bb4dbd90761dd26d0c16b00f1350636886cf1b0e40ac6c24cfb8b4a00dc0514ced80ce41d412585ab1b0932f6415876c8fe71d7c396c82b0e451c3603387f28e0717bc6b846ff9ae240ac6b740b180ca02f48658146800f22cc6e28d9301621bfc3868d710d9e1b448158d6f093e33b4346868106da36841d081cd05ee0eac16e872d1ac2001c381470d816237146c982c511661b44367868d0d02) (q (ReplayFast.packedGroup 6 0x35a46b186e71799237e46f86d30dae074c0e583c701aa032436886cf03f607f465b82911a8a1b9c685cd27179b0eb45e648df894206cc0318091017a1cf440887e90e7620ac3b6873710761e0c36986d703a6072c1e3883f048a16ac1a888df0b4612840d980d701aa033c06486cf1b9636046cb8291051a00c4149843305f213cc315856291bf1b9c3a186d1179918a636986d700ea074c0e583c7094208140d980d501921b3c6858d131a0e343c68686e7075a0a4446f81fb0c510dc636986d700ea074c0e584e1078e128410281b301260dc46858d131a0e343c10083ad0c5113862508bd7040a06cc06b80c900c61b443678d37035a342c69f90c31a1a42b405e85ef2056120c39d84e11a2e0f341ef882b1a2a1f046744d3f840a06cc06b80d5019e032403186cf0522453c01881fb195e023c01b80bd107e1cdc2d185ab1076345c3a4c71f0e9134de2508bd70366018c04880bd06e21cf440887e90e6e20ec395807503a634fc3738d369a7f024406a80c90d9e3604146914f052632b465f4d378366157a691c669098d33ee373855e86e312845eb81b300c6024405e873b10561db439c883d0fa21d4c39b883b0e5601d40e980d701921b44367837109060f7c2448d371a4633ea69bc0911ada32d401e80a29a47018c658c5ab218d0dc604884a1036631e46e685ef06e131e636886e706e62e7a5ebc0750396074c10280d50da21b3c07280e701be341c6988d3d1a5632c48a784891a4e34dc5adc373166f17bc5ce483fa0fe091a03ac07519ed0dc6238801103450bde36790f480eb1a3434081371ace01d417b838706e20e1c09b820503aa0d5c36886ff03ce2d6a17bc2f71b5d208e06b86cf01aa43d23adc5ef1b0118a6167806301ce02f439b873b107620ac3c1876d05fa091c32a86230b462f5217bc0d5026e18a417b8d2e80eb18a409b820501aa1d6c03a8d1305ee341a03ac0d5026e18a43ad8b37075601d46d74749885a10d403e473f907e208c33b40759ace18a409b80d701aa1b3c17b83a106a201d416082c7059e34ac6938d3d210e0c2c327407580c604143a48d370932024409b81b301ae033c039915d0ee21fac39f870b0e9602f489d814717ae01d463c84f309fa34d4691844d03fa10ac1e680148e9306cc06b80d501921b44367902b090634d401884fd0522051c6938749058e424483a4b379ba20bdc69d475b9ace04dc3468681070e0dc41ab915e8e871b448af838907222e7a37fc6d1166e2f341ca8b7a8c531bfc3a18d670da618a41a883a10dae075c1e5816b01ca06cc6e0875b1a923404668475b840a3444048816b01ca06cc03191411afe07743ad82c70ec202f44088499093a1cc467d8db899a3018c6684d0986e60e5a670c72d0f0d1bfe1d586ff06a20e843a14cb781aa032436781fb040240023a1c1d7026e08140ea408180c6020237fc16b01ca08140d980630c52342c048913b0e861d2441d88110e3e1cf437f80bd196e34fc668c03b00f132de07280c30192018c03c8035006e32d489580ad1ac60a9c8354cad806e028237fc6ff1aed18a60b580e5040a06cc66b86291a1e32dc6849141195a343265bc16b01ca08140d980d701aa018c36781fd211e436c16787eb1a3e1dc466846298366335c314816b01ca018c89d874310761c7c65b8cb9006e01e266bc16b01ca0b048474cb780c605ac0d9913b0e9220443b7874310761c7c07280d701aa1b3c65b908f00f20b3c001803b199e334612485a30ca5333e6c791411abd32de0b581b301ca32b6163908e8c53018c0b581b30c5244ec3a1883b0e3e1d24408876f02d603940d980d701aa018c367908f00f20b0416382cf000600ec6a28249229e168c3298d8e8c5305ac07282050366035484782c1058e343c8a78d0c840b035406486d10d9e18a41028cd71aed08168a28ce1195a1ef41024cad8126023c04a8cb70912361a102d145040a32b40e481d10366018c6678d811a4e03940b58d55017a1cec668882b0002437a6aad14501ae035436782d10586363c87a8d7a99a332b40e491451a4e05ac0728d58999f32b40e481b1199e44bc0b58cd0999f35541028cad03a206cc0318ccf000244140a082c9219d333e6aa8205195a06cc06480630da2333a6aac1c900e603945eb80df1aaa34aa84ec06320dd368616482bf1b2d3566031909c99a344246684d55833e06b40e480d701aa1b3c0728cb10912356469b4ce1a28a081465681c903a206cc0318dd11a76363407280930592355405e873b10561d1c6704d5581ae032436886cf1aaa37ac241802f035d08161028dc09aab035c06a86cf092e126c6f28df30b9317243294d4d8bde37aa102c62901aa032436886cf040a335e66b91071ac1335e3148cd70dfe32b40e48d2502d607446b491490366018c04982c920dd335e01c910919ad1bfe36886cf0dfd081610287bd8942232c8344205995a07240e88063040a1ef441d871f1a9a00ec6aa8da11a6135566a6803b040a1ef441d871f228a32b40e480631aaa349c6d0c0e51b41440e1688d8e9aab08143e0882b0e7607240d980931aa935662f791629a9b08143e0882b0e7645140e481d1036635fc13180931a9a355603182c91a5e039405e4d51875a0bf2102ccad040a440c13180d70192018c03986d10d9e356481584831aaa0f341ef84fd1aa2) (ReplayFast.packedGroup 6 0x37c69348d19be60b2c36786d12056379424f8063017a1cdc41d872b11a2369c2448bf31995234636786d1205633e46f98de5093e0b2c03180bd0e6e20ec38f873b10561f043b682671be60b2c6f2849f00ea018c34486811aee173410085ab049a234420c841b06a20d5c00284f31a0601ec0b1815e99f31b3c368902b1bca10e42428ddc99730b4c8a74caf84fe003c0d04bf3852e32b23f3c09d0da21b3c25180fd0fce120a465c0631bce232c6f04bdb8c4629d25d7c72d0ef12e5604e84ab0da21b3c2418025172a193a5ccc0e701be32e217dc6cf01360a4401182fa972b027431442fb8dae1b54367809b051a0a4406d820705f52e2e279816302b51f9e01280da8c5312fc06d42fb81e20aea102c09b0d9e0b7c14880310da212ac24140b78b4620fa03bc4a70d9e0b7c80c40758d9e035406b820505f6039c06f80751a1e32bc24490f517b501d617d80df01ce01d406b80d50da21b3c68f81cd0c52169465b80b700ee37446f58b5b1be501de05b82fb01be18a42d28d1f039a1b4436787e7173a2e7c03b86e71a1901de36887e701aa035c03a82fb01ce18a465b8d1f0396341403b8b9509ee37c42b38b9880ef06cc1028075228a430c68f81cb039a02dc06a80d705f6039c3148cb71a3a1d5441587471a0a04146f380630da21a0434584f30a2a050c226807717151f9e05b80d501ae01d417d80e70c5232dc06f85a51a3e07340e586d10d021b3c345837319f2374c6e685ef0fce14545f98dce8fcf347c0e680d700ea0bec0738629016e0dcc6e59145175e451a05bc0d501ae01d417d80e70c5232dc68f81cd0396451406786d11b0236146778d8d1b1e1b9c05b8c1909ee362c22685c1086102de06a80d700ea0bec0738629196e45146c78d1f039a36046c686e7039633bc0828d85016e06cc03186d10d021a2c27985150ac611343f38bf7105601dc3a38142996f1b3c32785c90cc2367a5d7c0c3089a159c69146299a3e07340e582fb01be01d48a286d10d021b3c34584090a3632dc69e8d3f06e62e745ca8b9f1a8a17bc3738baf0c52340a6a2cdf309fa341269fc68b0d02102428d86d10d9e374467c8dd3197e13f42448d0d182d34f634586810812146c3688d8119de36346c784fd0dce3062314d0850c52349e2448cca975f37b46f586e7175d347e17d80e51a5d34766828dd3020a0dcc0d34d19a28a35fa68bd02b08de3732683c6e71a991d063a080bc970f2e1c6834d138da21b3c8334d0d8bde3732683cd810596374a673c0bd0e6e20ec38f807c97bf018c0b5814285f701d413382fa96f7018c5bd4bdb80ea45141028bd5835a42b468f44718bde11c25e6c6d10dce295a5c3c2c922052dee05e873710761c7c03188cb807a10e403e45c98d9e17223dec3730022069a17dc2fb1b2518a627e86e7172d0bee03a88cb00ea45144598ce905f6081486181b300c61ef43148d1f1a7a454c0e58d051be6041483480bd0e7220f43a981a68c53018c102807505f622cc8a28ce90f7a430c0d980d701921b443678b7b170e17bc5e680bd0e7620ac3e0862917aa341c68e8d19039640ac2418ce71a2e0f341ef84fd223e105a314cbcd0dce18d406b80c900c61b443678deb2056120c6f283cd07be18a25e6c6d10d9e12845e64bd586e62ebe3688b9e970f430c0d98d271a1a43740e580bd19de1ce441e8753020a068a5bdc6d10d9e06b45bd8d8d0dce31225bdc37316f52e068158dea96f71b443678b9c8f7b451486181b31a62344c6e98d811ba2072c5eb8cf9017a041439c883d0fa211bc0d98bd7017a1cec41587c10da21b3c6e690b120560d446e584fd01610bee03a80d701aa1b3c3de864f116634fc3de807501ae1b3c06a864f11661b4c36b81d7078e0bec5c0914519d208143688baf170e454c5bd4b87840a01d48a290c30366018c5c34baf840a01d48a290c30366018c6e98b87a0e61b3c313863117b92e066d782ef01ae1b3c06a864f00ea45141028b8717022ebc8a9825917a92e1e17780d70d9e03543278bdb170e18946e24bdb80ea451413b8d7e85f71b4c36b81d700ea035c36780d50f7a193c45983c7228a0bec69f8bdf17062f6c13b8d8f1b021b9c6c64d3f875a36ba17dc075228a035c36780d50f7a193c4598ce90da61b5c0eb83c7040a06cc03186d505f634fc04f82b7138d0bee86186cf05f62f7c5c18bdb0c76454c6e94d3f875a374c69f849b093e445a69fc20500ea451486181b300c61c1a3dec7bd1b8134de0b5913a9a4b43cc6f384971bd9345639b80bc8f7b01d43de8655040a01d48a290c30366018c65b88b319d202f439b883b0f0635446d74ce99b420b0c6c04cb7919601d606b86cf01aa406403a4bd78da21b3c24c849d1b9a1d268158dca86e30c2c146407580ea074c1b884e189c20b3c1688d6889c335e41668dd286e337145eb807503a6081436886cf06e235dc6e88d1d09c236341b9874909362f3624f88dfa1c637aa3a4c4e11b1a08041028d1d012206cc06b80c900c61b4436780bd0e721cec41e882b0eee1f0413f85ef1bd640ac2418de5079a0f7c2d5862999d23772270c2051a3a02440d980d701aa033c06480630da21b3c148803103f6081c2418d5d1bd600ec24d883f017a168c2d587371bca20ec3a4437197ae01d40e581d30dae1b4436984e1078e0dc431488df1a4a)))) (q (q (ReplayFast.packedGroup 6 0x10e407f8103020a36946cd8cdb19e6061445c48b58da21b3c45a4ccb871a0bf265bc4f30a16332c68240058122018c05e8739107a1f44002846a988f024403180bd0e7620ac3b69073048a0d443a14c418b5a2e2e39f87fe970f1b3c16f8d0f0ca6168c686490ba1fe30fa3f3c4090d021a242e686d11b2e358c6d58da70f831b9c2d58c428eb7024403182f71b4202f439d882b0f821ce441e87530e6e20ec38f827500ea1b448a388cd034e03fc0088001020a105c03d8b8b19e51d1e0488063017a1cec415876d0e7220f43a9873710761e0c38f86cf1ac236046c5807d0b4600040018649034e091432a838905f918f636886cf1896311431a8c408603365c63c8daa85ef01d436886cf05d20c0403782d505ee125431e8cb71b8a03f406d890d0c76242231ec49505aa10243f38cf91a490bde18082d500ea311c18082d5228a01bc03a86d105ee1d6c84f83a906a20d8c31e80fd1112036a31ec09100c618f45c382cb017a1cec4158747094a33f23adc2f706020b548a2806f05d201d460b8cb70eb6345c4858cfe8eb7371407e87e70eb6036a485c6d1121533fe3688d8f1b021b9c07e890d01b5305e253863d170e305c677cc79166d305e2528dca970f129c2528de68c7b12946c242f786020b5403a82f707520d441b18b8719f218f25c3c2f7060201d416a83a906c60d44253863d9b8a2e1c31e8dc096f72dec05e463d88121a04345851b0c792e1e17b830100ea0b541d48363228a02440318cef0fce0b2c67f80bd199e2dee6e987388c7b024436886cf020a13f460b8c190c7a02c217bc30105aa4514048807500c62dec17b8b87017a1ce441e87d11a6a02440318301228a0b545bd82f7170e02f403780750da234bc485c373119e242a5bdc301228a02440318b7b094e2e1c05e8dd10e7220f43e884a71a0d2dee18082d5228a024403a8063094e2e1c05e8739107a1f445bd8d359b0237143f38ccf1b992dee0488063017a1ce441e87d10ea61b446978373173e2dec0d386e71bc20044242846b1b7134be39c883d0fa20c0416a9145012201d43f389031b0d311e0df8c47213e11ba3adc75b1b99345e8a28b378da21b3c6f28d8d1be640ac1b98b371bd5341e180914511a302446f98d8d11a2333c6f54cfd99fa34dc69a4ccf87aa11c25c0cdcb1a2e3712481c3d508d522e602d812c88df06fc0e08dd0860301d4180846f092a33e416b8dc51192126c3f38dea88df0c0416b807520ca1b44367846f117203f43f38cf901b635c46e2809b121217bc6b048b9860211bc67c8dc505ae01d483286d10d9e240c6da902b01fa36e406d809b11722422481c46f06020b5c03a90650da21a24340840919f237142e685ab1206242e07e80da88df0c0484f846f121612946da4ac3a13e34ba485c4a71b8a359c03a830105ae0ea41a8809100c60b3c2d58749a19202f2237c1c1036a34ea187c2c720e90c0603a86d10d9e0c3c07e846f092a33e488a83010e9111be1878dd1061e03f4048807500c61b4436781c1121633e42708dc5017a1ce441e87d10602372c038902b1b9a1d6c06d82d308dd1d6e36886cf01361d6c48443019b8a35a436886890d021b3c20485ab0b9a24044818c3f1736310c06d862505a631046c0830104ee2b0a485c30f1ad21b4434486810d9e12942538dcb0b9a37142d58c3f188618943348c40861f01d418784950da21b3c48588c91be6127c24d8b811b25242e24a8cf8861f01d43688d7519f20c3c6bb8d790dce03f45cf890b121a036c1b99150861f06fc04880631aea33e427080bd0e7a20443f486d10d9e0c3c204902b199e376c1b98b9d1a0e2e7a6edc07100ea376c6eecd8d01fa373a6edc1bf19f5333e0df809100c602f439c883d0fa21d4c66787bd1a250c3e03a86d10d121a0436785cd1b26376c2d58901187e2e6c62183730dce18946c6830f1881376e39c883d0ea606fc0488ccf06e606926bac4a709c235d425283709aeb06fc0488063017a1cf440887e90da21a2434084090b9a376c2b1cd771af21b9c2b18c4309ea104c6ba846117ed376e0df809100c602f439d882b0eda036406686d10d9e37742d58b9b18860dcc1ca86e71b1a376c1264ddd837e024403180bd0e7220f43e88753199e128c6dc87bd8f7a11aa3dfc7bf1ba720f43e84dcf81360b4c06d4d938da21a2434086cf1bca379c2e686e718862e7c624890b0c460dcc6258d85061f0b4c1874d8b80c602f439b883b0e3e01f4001883e861f1b3c04d828d061e036a6b7c0f903e111be2378d809adb35dc67d8d788ac71b9c2b1437181b2033436886890d021b3c6f28de70b9a1b9c5cf8c4918860dcc3118d8506e2312a6aecd61197232d26acccbf197236026aac1bf012200441ea81a706e6340a6a6c0bd2196050a698c6cf057a4062623c19f036a311c6988d4986c60ea26a2c6d10d9e120e04e84829a7f419406d4d3d9b1e32e466645c985c6172205bc063016d332e0df80911995333e39d882b0eda1cdc41d871f1b1e026c8938d79070e138403a80630d9e333c16981fd19a20a441228163004600b41a8835702b23412693c357211d348e69180771b09348e24b8d029a3f0b0c1668d629a1f1b3c16f90989a1b018c3678d6f1b0a026c16f90e09a0701dc6c34cf98d9e4532665c10506ae02c2468cccb012206fc1b988d09997) (ReplayFast.packedGroup 6 0x81413c83011b4d09e6133820500ea001407380df00ee039406e86d10d9e09e465f8dc5012e12246e685ef120e0bdc25280db05fe0c141818ac5188a2f2c1d987b70f72207c7ed42f79ad2371436886890d021b3c2e68dcb0b5630fa13cc075000a0374368820506e6233c466807705ee036c346868104f10bde3688b9f0d9e2e743448681094a17345cd86351b89081600280e700ee1b4436782051732365c6d58d7b012e369c89386e70fce31246cf82f71ff2310c6cd86231896113c2ef8bf707f230f217bc6d1000a039c1028d9700ee36ac0728da70dce2e6404b8d7b224e1f9c6cf84a51a56037422785d9098e2fdc2b3848f1b4a10f46cd4205800a037c6ac8267000a037c6ae80771a7a01d406e86d10d1a1a0410282f71b2601c46ee86e7121a036c13cc30306d209e217bc6d10d121a0420485ab0b9a240462186e71bb9081603b86d10d121a0436784a50b9a0dc42d58c3f18861894334863c80ef129c67c800501ce365c36b86d308e201d42538cf9000a039c03b8d9706e61b4406e8b99012e233406d82e308dd001617b8205000e001410286cf092a0b9480c4205800a1b4436782050ac623242d28373173a2e7c31d8df28b4b00142b188c91ba1158e1028005092a01d42b1806f0b920b8c5ca85a51b96125c6e645a58d9e125432780750da20dcc46786288ac700142b18bd71ba1158e17b84e18dae1b4c2378471878609e2237c68d0d020da217dc1ef0ad509e63a186fe840b001410288c91be6127c24d86d10d9e237a102c005040a09e46a084991b1909e624e8d8c840b12541028d0f1a4501de6bd82df05f5001617b800500ee001a05bc4a70c9d01de84480058eb60bdc04880630da21b3c2378005228a33a405e8739107a1d4c3bb87d100ee02dc2708b8119d211bc04886d106e6233c0d3800f020609e41498297052a33bc23844e1816e01dc237809100c61d6c17b8005228a33a405e8739107a1f4439b883b0e5613846e28ccf1b9a12245f98cbe89c302dc03b846f0122018c3ad82f7000a451467480bd0e7220f43e887770ea61b441b988cf034e003c081827905260a5c14a847118f22342238cce5199a357c02c8768816f34640024077800a0b8c36784a711790016237875b0122018c36886cf00ee138405e87370e721cec41d883d10561c7c3c187530eee1f443b68563000a02dc6e58d691b8a40ac6e690c708e2168c1e88ff91b9102de270846f01221b443678373173a069c0078279052e169405b87031af102de237809106e6069c00080ff0da223345cf807500c641d4863807906a2232c0b181591a3900162b1846f0122018c03b84e1017a1ce441e87d10da21b3c0028dcb1ad240ac6e680b71ff237241e8846a816f02f439c883d0fa2168c857883e800b11bc048806300ee138405e873d10221fa46b6856308de0244031807709c202f439b883b0f061d6c36886cf0f7a026c05b874901a203642d18005116a232c624862318961c1c2f38293085a00c414748cb8da21b3c31a862b19962e7245ac73710761e0c368868d0d021b3c6f286e71892188c17e83690e8500160488063017a1cdc41d871f1a26379c0028ff900fa378421a843d086232dc6f847bd8ac601dc3ad82f700ea1b5c36886d305ce363c6c28c1700e22cdc373890d01b603ec1e38d0a8e93026c05e873710761e0c3678749107e0d440fd8743051e1d1e14982f4816f026c3ad86cf016d158e237809100c601dc27080bd0e7620ac3b68739107a1ddc3a9873710761c7c3ad84090ac61d1c1b98d69196237123a3c6810d12173404886d10d9e2e745cf88cf034e2e6c00781030c6a09e467288cb05260a5c02d87691999158e34080770d1210242e684e108de1d6c04880630da21b3c2b18d691b02371404d85ab187e20fc62181fb0c4a0a3c14987068ac701dc340868908121734237809100c6138405e873d10221fa4368856300ee1a0434484090b9a11bc048806309c202f439d882b0eda1cdc41d87830eb61b3c3a3809b0f7a195438382fd05261d0c147835103f609123dec6810d1210242e686d10d9e1ef42d5890b0c791ef6204809100c602f439c883d0fa21cdc41d871f119612144818dec8e8f10243688d8f19da16ac5cd8395188502de14887bd051901de23782f701221b3c25380771b4222d46b48201016e1d1a45ac09100c602f439c883d0eee1d4c253875b0da20dcc5cf88cf034e003c13c8293052e0a546238063017a1cec415876d0e6e20ec3c186cf20ea02dc1c8911c80ef11bc03b84a7116a372c6878d80916b11bc03b84a70eb6024403182c3017a1cec415876d170e35046b0865d0122018c05e8739107a1f4425386cf0c9242bc05b407780ee0bdc6d0875b0122018c36880bd0e7220f43a98777116a35a41b988cf034e003c13c8293052e0a54623d0bf196922d639d882b0eda129c03186cf218e168c3a3c65d0c9101de3ad809100c6129c03b8d311b0206fc05e87470e7210e441e8d830ea61f442428d5508d6340a3dec1fb0526311a3adc2f70eb6001c844875b85ee02440318d97037e1d6c6d582d1017a1cf440887e91b2e36ac0df8cfb1b4d1d6e36784a70eb60b8c80c475b85ee129c6cb81bf0122018c68f80bd0e7220f43a987d10eb6367c45a8d0f0f7a35ea3adc2f71b2e06fc04880771af6451c3ad81a70876)) (q (ReplayFast.packedGroup 6 0x107220dc0690835069604881a48493019c124424d80ce0932125c0670495051e0328146828701940a1414580ca05120a0c065028111ae04a846a8147023c05140a7811e029a13fc09304fd203e4198824900320cc400479790661e5a3fac8330fe91c1641587048ecb20ac3b247ef9076345237ec83b0df91f3e41d880e8f7320ec3e747b78f721eda3d1c7b90f451e4e3dc87928f031ee43c047dd8fde1f723e6c7ef0f99202e40e880a9007207440147cb903a1f2a3fbc81d0fed1c3e421870e900b210c40247fd90861ff23d6c7ad10251fb63d687ec8fc71eb43f147bb8f5a1eea3f4c8110fd11f8640887e08ec320443b04701907a1c0233bc8290ced208641386768e1f208433b40158e1e0052385c70b00291c2638480148e0b1c1400a47018e02005237ec6fd002922d6072876d80c61db21cbc373037e0b241cb430f80ce0c3a3f3c09b20611f460388ff2847703dc11d434b8d360d2a1a6c69b06991816367860484bb01bc12e429181360a42144c09b05110a2e04d828a851b026c14647bd81363fc2147c09b051d154e36885528c131b3c30445558da215522a8c6d10aa110b6038842c82b301b40ac415f80da057a0b0c06d02c10236035808c815b025c056415d80da05720adc06d02b5168634c85a08c0f1b3c303460b8d9e182a301c6cf0c050d2634d8348869f1a6c1a743478d360d1a0d5c099035506be04c81ae8aaf1b442ab442f80e210ba218c071086110ae038842a8f330f94808478580de3f5a3bfc00519451df60028c8c8eef001464a449189221b923bac2e520e101d603a8f9a8eb71dd413d470d81d206d40b8870d0e471c8c415875f03bd09f630d86e480eb1e643e880751f020b0c13e875b1de239247798eed011e0a5c10087e68eb71d6c3be8f6e8edb340403c475b81220b0c79e8e151cae0dcc0738037052e1ef213ecf6f0ea60b0c049827d1d063bc47038e49007208040738297225a09ea13ec0930ea6072c161806d037e0dcc13e820104fe1de4415875b02b2058c465475b8586080407f81a684fb024c72b8e95052e040c13e875103411d4e0e5806d0302425203acf8100ea3dba39cc58b006502f640e877e80eb1f443cc88b5017a3d2477b820102c6024c16181bf06e609fc3bb883d0eba3c1471580e700e902f63a98ef70e7202f4085874780a604b239cc2c30402040c0d340bd8586024c100837304fe1ddc41e87850e721de4415876d037e019c0368dfb1d16039c1d680bd218e354424a85a30caa18b475a8651018a03543a381588ea7024c161806d1c2a3bc477e80e7037e0dcc1d687531d2a042c0ac815d01863d84467883d0eee1d6a467c0630e721d7405e849d1eb6078428581771ebd1d4e0b8875303b922d604982c30fa21e647a48201116a058c0c088cb10561de413f88cd86e63bda465c7231c563a7c464c0e70e1922d60e5806d02b2006c08588b51ded22f62488ffa916b03b404b8373015a07c40f7861f0df20e04372869b0cf6338c304912115f51d1e00d837301260b0c04b827f0eee20f405687850e8d1f467c087991e921f447b7482387061fae30f82b28fa30b0c04982010fa2208c3be8e491dda0a5c3f3c27b0eee20f43c287e68efb08041618e6701c60a5c049837304fe1df43f58733034e000405047e785861f9a411cef70402024c161837304fe03ac87e82930eee20f43c282c31e0a1f9e07483ad05e91f461008093058601b407981cb030e056407f87d10fce3924071829704f61ddc41e878505ea207e1d581ee8fcf080416181a68faf0a5c14a8e50834f024c0df8373034d1f46079900d201243f437c838107851d4e04987610eba204441e877b0ea632ba3e0d0d50eed1ef6896827c8f531be41c08fe68f333e6c3cc8ef51e823d9c76581bf06e6041416682010ed11e667a48f6f1dee080404982c306e609fc3bc882b0eda019c161847120e91dc601781328ed302440d3475b8126025c13f827d03fe0a4c84b8f168eaf159c263443380e210ca0d3c1a704fe1d4689887568e930b3403381bf1a1241d41e4c76d10561ea21e0c3c90dba0f02238cf4906ae3b4a17bc7ad0fad06c641d875080ef36bc17b80770d1a1a040d8836b0da61b5c2384743811e038c14d804101411cf600a91130ee109e60808165028101de002807704ca324203bc2f7221601da0d6c2710e0501de002827905ee09c40cf81ad000a321464f8c7d00ce0b3404a81b900ee32ac24d85ef19121e648a08cb90526320463b80e10082029217bc2f704d21c0a39dc2650e051cde0e580da8e07001464846ff8296047231ec3dd080d18a621285168b9301447fa42f785ee36ba2afc8110fd2157a2d2c29b01c641ca123c067048d158e0c385dd0119138603590b286e31cf405e42f789c20dc417b8271000a32ac5e68ca685ef208c17b4371800a09e217bc00504f20bdc367809b05a60a4401183b306e111be3118b72876703f425280da86e301dc13886810d12173400286d1190a32ac64d87c1194d029687780a4860b279c1c889fe85ef35fc03b82f717a90c0618280da85ef09c400286d10d9e325464f8b5b195509e61388c9480eb0eb40ee400580ea0014688407580ea41ea102d0a30e3d01de2538cf8800b01d400280dd00ee08145cc8097000e0b942538d3e840b01dc00280e5158501de00280e700ee) (q (ReplayFast.packedGroup 6 0x6c448387210e22399c01b80a283630b1c1ba871f040236f413d8293099a06c474f44cd81de430224ac06d03a6036a1baccd104da3ca2040cef717e63d2403a837501de03e47cd8b37058e08041b9808104fd0dd65f98f4900ea2f7c09b88bd037e12540df8b37058e0804049806716b621047538103007201e438f90ab1b7a1bf418790e504fe15dc3578375099a19dc38d835c917b3d245f982c704023114040827f06e612563358e7081030b1c04980670ef243a43968cbd229601e404090e5092a00f401b84350822168c73b88bd1cf1311603a8f4917e631141638b5b036243047534c478c2218220d8c103007206c2622c2c70402024c033837304fe1de4874912b0e5a32f48a58cd100f202048728495007a10d420885a31e6e22f479c41a7834e3a7a5efc2c704022f7c76e837304fe1de43968cd100f23b0c01b8c4497bf0b1c5ef908f06ae3e6a622d12b1c8d2d6e14982ab16b63cc260bc18103dd2fce03a82711c551cde036873697bf06fc0de8edc966f06fc0da8f0a8cd700dc59b46658cd619943724bd781be00dc03c4bd587560e5c1a8875308e1237e0ff827b11be088a5e6c12d026a043c1a34b9d8ca2193c421c5850c111dd61e7841680eb01d47c0475b82160582399c1d300da1dd2386c15b005e10aa316c1df01460d86388875c80eb01d47b7433587c2101a110c36506c21a52059c57f0c11029e306860880eb3d2410082c100ea0a5c13d91550e66038c05340759dee399c05981b501d2024c7a482c100ce01d41108e2b066a058c0b8817702d63ecc74f8ed303a6042c0ac815b06a2142c7da82b5861e0ad47d54335836a1c344218ed301e2074c02980e9015a080404982c100ce0a4c13d875b158e20443bc90e9075632f48a5830f0c5a0d4419a484381e2210a5ccc59f1795210e09b870d00a606d4421470d8e1a3a7a5c3cfd309423f42110c0eb04412cde466807895f70c741bb4ac5894a10aa486c143202e1c22333c6670cc7198c3724843921a03a41008067057e024c13d88110ef243a42d1872d219a452c03c8081092a000401e84350822123c7718fcd10862092270c2e50ca108860598f4909c2058c5cc80e9036a080415f827b0ef61d840ef40b3844202cc7a480e704020afc733829704f645543998812920f01e401b8e668faf0804855824506a20e7a1dec297006e2cda15ad0831739088678280b301ce3d24100809300ea073407687d702c608844208293056908860b180ed039a039c00283871d3e040c0ba8db71f66088479483bd0ace07da1decbaf077a124245ec3dd08591f5e0e680e70fae2ebc45e884105262e1c1d5870b81da00146db870a917b1f5c02a80ed04020afc74f88c90e3e36f4486827a8faf3ca407382bf052a2d6a059c0b3117a38ac13782bf0fae399c5628f2881673c140598e2b01da058c270c04b09c108861008067057e024c14a8afb008a204413d87790eca32f43828223044209142bb831b0d5e0ec43d88feb0e7e0f4e1e98594903f00b40ad42b5903e1d6a059c2b5016622f60718e6681670ad478280b31c551c2e45e81f4816701d40e680dd016624140c684b703e102ce5e680b31e910cd64838fb68167080415f827b0ef243340598335030e064c74f8ed31f66040c0a184f71f690cd602580dd09c10ad67a48075066a0ad478244338216056215ac20100ce0afc0498bd51bee0a5c408827b0b461de48aa90cd197a1ccc1228351056a1d4c70081bd020a050c81184f3082a125471e8433079a0f7438580431c750ad66fb82b51bf52f560e68bd504de06340798201103e2f5a5eace67052e080415f827b22aa1ccc5ea4bd781262bec3ad82971ca12f5674f8e67056b00fc05042b1856a1b8c15843359e9201d419a8f050402024c0e680ed10820a4c3ad83ab03de06347154ac7857e2b1c13d4bcd8526418219ac3351c552f2e1ee8449080d2ebe02a80ed055e02b25cfc6110dc90cd619a8b99852a2e625cec49d20452e6e0168115069208f219acf490402019c15f8093102209ec3bc91550eca32f412286af1d3e040c19a8b9984de3ca219ac0450e1608841118577066a0fdc2ca84cd0b512e562cf8406970f0afc04982f50eb61e1c0018b818e5a01e245ac1b5007222d20d8c0790e3e06c40d14b5b83fe00ec59bc27b175e01e215bc613056d2bee049829503fe1d6a562c04103fe09ec8aa873301412b0e3db83b087c30f8c1f08694921b0a4c056490b83821fba483c2e5074d240e0e681ee91bf1d943bc48d18582233e0718041053620f2466c72111971c44051484389e610c23d3c27f21d21e9a1b7c15b0d7a0da20d3c103034d01d67a4807700ea0d444218f891dea3d9c1648373040209fc3bc8cbd04890d9e1b3868706dd210e7b78f49058201dc03a835104020c3c3b590e904fe23347cd483f838242ea3adc2bf0eb51dc600f8770907b023c86c45a5811e1692052c08f014920ee033883e906701c4809482b80d24312414c1b72169144e2898514904f0f9480a41a78592069a2b1c06d0ac509e60db8278876701c41d94825836e2f7a40ec1b719ad204e0478cac90230b1c878407d80c601f203cc06300f101fe031807e80f7018c03d41a181220682122c067048909ee049827a834702440d1441980d21062050c08f014111b604a846c882f01a420b441d80d2) (ReplayFast.packedGroup 6 0x1b40358ed11c5205ac7814f178c3a08dc65cccb9068d3c4e037806d06520db2785c5e501a603042634dcb81a603046e549078582241a782c2c1107520ae41582469dfb06f40df90449deb1a3c34982129de7073c778c50b0316056a776c3cf086e105a771c1fd059e091a075c04b01d6023276ec4ad085935261708d489d970b1407190ea9d8706f408281469d6b135c753c3ed0d293a560c0815a9d170b1c1264e8388e609fa3d6c5ab012a17bc100883b048e20443b982f10f5a18fa259c5351a3e12ca73cc19f08d2155273bc8050f1539c64ed81231265397e09188749ca301b40ad802701b5393e4178feb0b29392635e86949c8f1be480e4e3d87f238ee2b885949c2b13542a88ccf0a35381e0e68d169c0311ec2494dfb8d7a14426fbc5710fe220142f84df38c4615d42f84df181160662421c09d0136210a6f6c3c305d219626f5cfa91c6210e47d84de79c1e3d1421c8f469bcb1fd440c4de18ae2165c65fccbf0ff5377604b809b0c3a08dc15c4ddb845a0d3a6e8c6351db1373614d8e589b9719742634dc98bb609726e0c5371ae136f60f583ca9b733f7c3754da1813a026c0598097005600643088da09b6b361c44446158c2a1b926d5c6090c1618343284da7905e1e3480f4da58a5e048c82b4da1892612dc2034d9f8b2e366e3fb87909b2f20bc36246298d7218a26c9c3950745363e14c82951cbd3636417878d2231362e72782971e3d361e04e80990aa9361642b812310f1360e358903c8b6b16d434a4d7f870635fa3d0c80b0f4114f629e8d709b0315c42cb4d7f845a0ae26bdc1eb0ad535e61ae871b107135de13583ca99471a6c6514d75804e03240b088891ad3027404c8d689a1f00dc687807a9ae31ad43664ce9870233a26b6c6b50a7a40ea6b4c4d50aad358e84681409ac3083c10886949abf024c15f90229abb019c0fe86fc9ab3336c2414d55812a12643f74d5182520d3a6a6c1d1035535062f6828a9a7f1a9c3754d3d839a036a69dc4ad086134de1038288809f013c04646ed8dda20b269ac59b1a633fb43624d1f80da347a2ccc5710b3134be5ea85f29a571964692c7171069348e6248fdc8fc714cc3f18728802b0bdc00a4d1f80e2146268ec5ef08d906860de81050341341e0208d069a3344f40504d1781360b7406d4d158c221812689c0e700f1344638087209a1f1c8438888129a1b01946a64d0b80ba00ca684c0f3032602321e4c5870d761a521ccc2c904020d5c12683c907311f0615f82f50f8244da683c29b0142435c17c4d05839e044c0b04ccf8952333a681c1b7219e0512680c6b70d9933fe81a87b299fb09dc3128f7699f70e5482f4cf985ae0ea2679c56f0b2d33be2d78ced8ffa1fc2674c30707953396116834699c71bcc3724cdb89aa154a09ac10d035504be09a801b025d1bbe31286ea8cc71a5c377866299af18343724ccf87ca10b2666c7f51011332e3398598997f1e4c19b4cb98d22168265bc3f90b290dee1c6837a996b1af428d4cb18d7a0daa657c37f04660d3a656c6f50dc932ae045819c994f0c6c1c8835c99470dfc3724c9f86520d2a64dc37f0691325623d855699231e7c81a901e991b1af40a8836a991315fc3014c8588f61542640c6f706260f2a63ec2dd074931e634c827c98ef160c2c0803298971a8c3638c49a2520ec2622c31d06f92fce103828a97bf02540498b3697ab20c44044b8b860e0f0a5adc8310d8d2cde2b885f6958f0b74888490780ce1f14873908321d6002c12347e9971616ba20cc419040a01f23d3c5850c051dee01e84390832081403d47398e723e4c21e8f8e8e7310e421d8f908b8f073c08981aa8b87197c18b436181420d840ef43bd823206aa15ac1c306ae0502155c0e7058e08041de427f89aa15420d3c10d023707240d540b38c1e02ca07cc1ab20f2046c2a84081852a07fc56340759ede020403a8f4901f203745f980e501be3c1477b8163034e399c0d2c84100a60ab415540f99dee03e45f98f49058e019c049808102c609fc0d285c70216074c0ac815b1f6a3c142e183510a1606ec15a41a59e9206947cd470b8b1a1ce21b8c3710fd215722e3cf0502d63b4a2e1cf0502ee3eca238c5c30b8e1a5213fce9f02e23c1207ccef700ea03e45f98f490102058c3d38471120601d40408f4917e61e9c238827f0366072c7cd82c704020dcc3858ed284ff03e448341a5858e08041b981bf04fe1dec85b81a488e30b1c10083bb08e1241e0b181ee88e311c47cd42ab85562f323d3c0f9034f058c3d381cb034e0eec0f741a79f3608040d347d781aa07ba3d3ced302ce3a7a3bcc2ad0dc91da616b83168e1704143b4447186e61e9c5ea40af87d20f9c34a40819ede3bdc0408bf301be399c0408bf301ca01d405784711e0a0eec0e68841055a1c2a238c0af01022fcc0728f49016a3c141008841052609ec3bc8cbd061e0d443a984711f3502be0408bf31e9201d405780e51e0a3a7c16b81cd012e0ecc05a83bb0fae1c7c01c807f1f5610e42478fa2815f02045f980af016a3d2474f810300723e6c100806706e609fc3bc872d197a1c1403f90e5079a10d420685a31f5622f6252842c8f57113421843978f560e5a2bbc10b030604b2040c0811edd0dd60fe8cd1211609120d8c329068d02067a4807517e6020477b81b1213e07040da8f128363))))) (q (q (q (ReplayFast.packedGroup 6 0x2324393878905fa0eac0fa43598086000403680711da2059c035811f1f5a066468f83591f5d1cd61fc851f1f9d12462b38f3c87af01c41eb8f02877f06dc07283be87af0f5c0db806d00e206ec77343d7808600040b880e500720f5c5c0875e87af010c000817101ca077a1acc4f710bd010e038806b1c51009604982010e01004e07080a2800b033c01081aa8003034c00280c1086a131c000802507ae01c4037806d00d601843818c8f1c52383c6ff8e27093a071427e83cf1b9619a40098deb1c3a16ac20e87c7008637d424486671c563ac43d682a91c31010e04782c101c61d02002c0430002001403585671c11010e1ac8001004a00141eb807100d61c0c6478df91c52389c1e784cf008637d42488eb107063a02021c73501c2010c05144cf80d601c4714806d1bfe13f424e80d301a21f1c20e85a30b56133c71844918aca1242391cd250cad133e32e865086b30004037806b1c1d0006038806f00023d1c1ac803d000200141eb807100da133c2b3872301ca06ec1df8ed08e4701c478144cf899e000400280711d3a3c0c0c78f3c899f10d41ac803d00020f5c038806103ae03940dd8f1f1b9601e47d8871f09420b3c42887ee877f05ac391807886b3000401280711f41003641a86c8800300340008439004a0014036856706b239f40b58e8886b337f4000400d800210e4012816300da3b3c79e8fb6800310e41eb849d004a001421a80d3018201c4037806b00c2241c0e284fd1e8a0d642638dcb0cd237ac7be85ab01ce0034000435980de3d1427e81c5093a147403084bb0ace133c78085390a86039447c884f077e23ec1ac8d2b0d91133e42f81c50a3a14dc43586c9105e1f6427884cf028615743f6874c920f01b476749018ace3c0247fc1fd048923d613b8fd891df18ac2d647198e321b22430c6830a3519ae31583911a7d00960028071090a123c0128e9d1cca19ac7da855511fd19ae03580711c52037c2b38f1f0cd5009621a848500d600141eb806d004a37e46ff84fd11de01ac06980c1098e241c3348fe71c1900964308435004a005c2428407000a243c47a84131f6a15542ea8900921f034c060890e91eb1214477cf5b1f6a14e42aa88ee90c310d4247848500d600141eb80d3018201bc03680611cf63a4c72181c509fa00dc06f89071d1e3ab474b8669098e159c0ca8f6110be09fc43048f1902638a421e8fa0902710ec21b8e268ccb10e47d243bf893a01840e284fd109e000607382c10fde343438f800100f1001633283d71a3e10d406980c100e201b400284c71b960efc21d8ed109ee23c21dfcd1f00e201bc0368fad1daa3d2c7dd84fd0b56176447a40058cca01c400283bf07ae347c037806d00d601846938ea11f5a3b547a58f83093a10e45ca81c509fa0b040738fa50dba213c2b587ef04e61cac2cf8baf1e7239a414988129a4f01c41eb8d1f01a2033c037806d00d610ec7bf8ed11e8e039c0e2816f09ee0b048478d2710be0d447cc819b03d60e7a332c3bf07ae347c038806f00da01ac33287031c3a38a47078dff1c5a127427a843705820714713848d11e212ec47c848f1bea3ddc06780c10042005c2b48e6b1fe607ba735c84f00c2058c0f588db05de0bcc05280011a1919960358df8877f01ac1df8df9077e199421d8ea08ccb01c474e43bf8cca1b7421a80d301a2030401080170cd2131c2b583bf070604ca332c1ad07ae347c21a80d3018201c4036806b1cd638a46ff8e2d191e10dc3328e27098e12347fd8f7783363fd47044e6b835a347c21a80d3018201c4036806b0cd2131c5ca8fad1da236cc21e84f702de3e8442f848d1ff6066a5cacd1f086a01b40358439087639ac76a8fa509fa12347fd819b172a217a75bc20110750f5e1eb8eb71eed3ce600b8023068a08f219ec21d067a366c2cd4e6b9cd6376279bc2c721c93ade79b843b1f713ace376910e9c4310dc7104ead858207f414d8eac9d63030400b80ac9d5b029405084110e5e32f41234e918d4a3a36662903e9d03008400b81329cd7009400b8699080d0f5e7bb83d708723cda1ebc3d71cd63d6c0c78f089cd737f47d380e5091e19ac7354dfd8042005c0b1812c921f177c26343d9905e1e3481f43d780e23ac421a83d701a6030403784c71b963a9474985ab0bb2243a1ebc43507ae10e421d806d1d6e3a0475685671d1a3ce407284851d66125c1ea846b0fa6241c3968cd11d210f5e0358dfc86b316ac16790eb21ce107400883d907ae02c41ac835520231b0c800c70f10593fd60b684f910bd3fce651812a9fe31a3c34185169fcf0854037806b04e53f5e3c6833c9f9b00dc8374fb782d63c025caced502d63c1a483c025002e2e52006c907001a10727dac0cf02693eae72786c89f2711ec3014d0386ae0b346814f9183fa3c127c7c3d508d5369e3c683368cbf15bc2ca44199b4e1b22009c2cf058238c432f8e1c8007004c0018418861b0e0418683ca9ec301b40358f608ef70f3c3bd4f899b3616527c0ccbf19e53dde0358e2e9edf38b40b68dfe9ec33d047b08df900da01ac7b3c1651bfd3d860368f4100d638227adc021002e04b27a0cf4102d605c473d4f419d0e059c75f4147849a424c0a34f3d819e03040f84f3982ce05ac7464f3780e23eba798c3af0f6e212a794c78d0671397e72f88529e1717a47854f1f80e2) (ReplayFast.packedGroup 6 0x1b0a858c0e91f21420631a9075210234fa38ac7150d8934c66988e3a9d2b3a5483a50af82463c7a856c05d080d404618d9010a12f104c2929096a13f202484cc8010b59425e3638835100616b26cfc21d0ade367c83b50958ade1a847f7509386361abc38750918aea18d477b508f905e1e3419b86731fdd422e12a8366a1131aec1b650878afa3852842c1231255417e82f8fdc862b1af40a8851486030c5418044258d721094288507f84b20da283dc21d20ef0c6c19b4ea787d63a9a60dc521183541d62ba86350be141ce00088bea0d70ba4159506987da163a833c6351a7d2b0e561884aa0cb08bc159505f8636448a829c6b30b99411e80f833906362c9a779c3811de53c7e78f86c6a08b128c2414b5b8f3e1a7c5ad50418702338a756c0e31d59348e1c48d2291db000447650318722348a811c1d107494076017801f0261406626b8032a02b450c361501386160aea800c6ab07221baa7fac6b90a210ad62ba86a105693fce1c6910f20722bea7ebd01f20a6443a483c6a1120e37ca418c831108d3f3e29c85109f6f1a3c34185109f6b18ac8284f77839e41da7b6c0fb098d3cf640388170cad3a261838e889807189431a8c0298a7189431a8c529e73048c49e4f1f9fae20ba78bc4d90d2933362b88ccd1c793c2e0918928905720ac0cd4ce38d2e338a784cc4520824462666cccd0bed1bb637686c69def104c2d64ef3860e0aea604c81318113b9e7ef8ec69daf189482843d987b23f72769c793207d3b2e40588490dd508e620282390b413b2674c8ea50dce3a8a418c831221d3b1e3158d3e9d63072406d4e9597aa416a69ac3f91a693a2e34f8fee9d1308bc15d48858002221273ec20d05b60a42735c10d0265395e0e481f49c9f0c2415d4e2f872a42e489986ea96372c6c31a8b1e9c0b18ac6c94dfd85be193a6c7c69f0d4a2bc267dc6ab19f50d8607083609737042c5cd483d81c620f2060c0e1018123be35388ee9b17363c6c54df5811e3b2a1ccc1c30731232635188c88ac703cc2b148b582e222d2009c03f00250c3637b830c9bbb072c74a4d4983a635226e5c1131de535061c890469a4f1b440d7802f0d9e41e406b848303a201da644c60f191134661c18ddc9a271bc46e047bd85b61ef2677c0550479000e2d58002982f02440498c44853f087414f4baf90621b125cac8170cb12e0629d8518921f006c0178406920f2f5436349018d260db2415c15f0eb60672001c003105523ee1008e8a91f3016409948c98a42132c2814851925614ac49d484f8d5a1a8c3548c6c909b204c60386231819204e315862518011c9e01b87268f9f21b4828886a8f5b07f416682448aef01342bb47658b1200ca3afc3dd15891d062dd8edc8e4f037c68c80788ccf072c0768c168c970e0c78b46498c22162c23c86028c7f00e468944cf83a60e9a22fc64901b2192a207c56f19e618ac677440b80ae02b21ebc05108be02321acc1f11c8e07ba17cc6a10ade393c36242b5a0021b12150c72f0eca088a120c67d0cf2146a069c5530905030601f862c81771c543644061836e03a468640438aca1b92012c08f012a395a011c2c50fdd001606780c103dd0006000806b000a008c012816702d238b2012c023008601b40358dff08763b52011c0050002058c08f84911ec1001603580bb00de383c02180051c4e0f3c011874d099e38ba011c04300d6001405d8435102638b4011856701a60304263806f1c1e01b46ff800102020ad47128c8f0e06033c33383b903e9008e03580bb000201b46ff81011c1206dc0a184f304810016000806b00da02ec6ff81010086123c6fa803f090a38ac24b83d500461d1417c81bd000a3812011c08f00de01ac70780d100c2008c6e987110e02009423681fd1c3217b4706828b05260a8405080e31c390be605d806b000201b46ff843500860be4080814309e613e41eb8e2c85f3000403580bb091e37d401f806d1bfe040417c8e09048206dc00984f30e5e43340a142f98176010c000811f00da01ac2b38e2d0332347c71784f510bd0906035806d017637fc0218001023e065442f84fd1c5d02ee05d80e701be010c21c82411efa123c72e42418176039406f8043087210ec21a80d3018219a42638241091e24047d242419c96159c73440bb800200e403c82f904821c84388871f0f9e000401c8043087610d406980d1018201bc0368023091e02ec7628ed51c8a159c2638dcb090a19543348ed901423b4c764849f0b560b1431f85ef052617b41458ec681771c7c85e8001008610ec08083590ace12142058143017606f420780051ded103e38f87b91f1d102e21a84f307af3c2c2a2435980d6010c000811f00da066468f8fb909fa217a120c7250ec201b41208ebf1dae06ec0ef424180d6000408f806d032a213438f90bd008604041208f0904f3071427e814284830004080871f217a1c8401c804300de01844128279036e102c27e840f0e023d3412087ee85f31c7c85e8043087210ec000806d1f4a3b3c08082f90ace3e9c78084fd10490be6021843900de3d1439387890e3e1f3c855843501a60344060807100d6008c2638dcb0caa19a46f58f7d093e16ac16282f921ca18fc1498d411ed9010e000843501a6033c060807100de01b402183d71e8e3b440b383590ace131c6e586550cd23ec47bf82c501ce)) (q (ReplayFast.packedGroup 6 0x476c2cb43c78c4a46bc1e382e9219d3cf679e85f0a1a3072404c80fb21a1339e0318ce685470a8c3724f658072040c07281a31eca01ea8fec1c509ee4692776c49d1dd947ee04d82db01b547e624b83d5082d47de08181b503450a3614682890422180a6fec6011bf947d62bf8604a3e73d2c1ab8f9ca3e3039c03e438b87160eba8f7c5dd118923061c491e8917f01c403688c1117e2e0442d51ed848616ba46dc8db072223028f5c6bd11f947a618e83788fe703940ee87f300f5479e0cf90b8a3cb08546794d259a4a1b128f1c06f00da1a44341836ca3c30c7438751df9c1e16ac7144d119a2201f28eec32307120d6a8edd117042a09d415947ad85d20f0a39ec1fd0e7a1eb2744c3811d11103e353840ea3ab05948ea4f1b8c1a3c6a8ecc37f190108e630f82389c0318447004ddd821637728ebc6b722753ab60348eac9a07019c6814efd836a3bf22e1c2d90b8520fe048883ea3ab06dc8d251d38a9636ea8e8c04d011933961c18ce4a39f188432b51cd87061b928e5c32d0691472607d9070989331243624be597ca467a8e3cea11c5a059c76a51c5818a031c32751c381aa035c32751c18c0a1ef42e648d19f063cac73488d11e9546fe04b809d092546f604c809d0aad46ee0aa8514a37305541b65189970a46228d4c14b06d945ae0a883150d2632c2889c38d15e9429e5dc863517753da6348868306d53d9e12882129ecb42a43904955871a25525f0c05b02612ed65da8be09ec71af4889484f909e45aa7a0c3290791190e3218604853b09dc14e4f219e8238247b38df89cef39dc2f9477da14e1df278dc6410c093c6614a8afa9e2f1ae478b4dcd9ec6373478c4d8b9b163d92730cf711f060a5c7344e5b813a46a2729ce531ed2398414c8f209ca7394c14a829b1cb5394e72982971e352a361c8838d151946de1c68378a36b0b4c1464e4989aa39228d9c2d305b218128d8c2d3051146be1c383a29ef7073c0ad4f239ef6398c14d8f22a35b081c14751ab839e044c0ac51a987be00ca8d3c0d9051146960808142a3470b741484d459a8a01da8d0c36d06d2074c0ad478f8f1e0cda8c5c2e50ca52b7e8c58ade994f1aac6534bb5976a0e245ba519f871a0ec28cec3291c910dbe1b78366a3373e747dc86e71f7501860828060903b3b547168f831e9620747834d798d3e35e482451798d762e1434a4b43a2f22d0a8ccc38d1641465e1c48bb0a32b0f748b6519386da464608b8694a31f031406183a4a31b3e0c79582951ee1462e63882771769462635e8f16a30f18243218288a2db0cac1968032970b0cbc5c240d180de03448b65185829a06525c2c33100652d0e5c283951685459e1b6836905ba074c1d24973a2ce25ca62ec6bd09b20cc434a4bfd97fa31728c1cdfb0d7a4606349836896470e341c88b2297fb14ac5fe4b2fa0022cbc375517f9f3a3e0c1d68f06a2fb0e341bb517b871225a28bcc391165f0e3459751778d6e45ca8bac10f02221a525abc69f16ad07de06380d703ed45ce1988368a2e33634887516f871a3b1a8b6c06d019e0e941b3516b8d4230b28b4c39120a145968b2852d0a3e26328b3c5210a5e25b28b2cbf10a4625fa8b1c26d068d2f161c386ee92fb25f4296852317dd25ce5e2852312e545861c883a2a2bf1a7c274c4e91a6124fe295852f127d456e290852f12812fae295852117d52f8e295852117c525ee8ad89870a3e25ea8aec9af0a5a304a8adc52d0a462faa4bec97d0a3e262a55fcabf0a462522618c69f0d4630c28aac69f0d4a2dca8a9c31704e545461698272a29f031406183a6a29b0f7421751498ae217c28a3c13d1da945168988346a2870e441d751418c4a34ac8244ef78c463bda89ec2ef1e612d5e35486ab16ad2b0e5619000a2771bc42a186cca26f16a46795133897a12bc06d50c5843a4312861d0c30b2d1d9635c86950b0f161c3b250bfa17e00ca376c69f0dd932fe09b8366801b00342cb4599997e1662898c227046200ca897cfef042a40a2896c31b0d56203a82ec6bd20b93f5626b83c88f031e047ea512b8f721caa006c7f70019449e118834ca0231a948085105863644127f6c6c31fda36024c0c52f0a422602611c6ab0d62308a6dccdb9102944162b884cb0e1e1fc43c5859909de0cea62dc26306d9314e629910518b5448e18d81230671447e38e8d80a23b08541a34dc99b9209ca765cecb222f15c42f947819b021e043fd4de1843a3782888c2ef1fb6445c1d74be599fe0ce2239c4730aa925e68888be50a4625e288bc7170f69445608b815ca227135c34a51118a3e14b44c0510d8c4a40025f4c6a717d1442e1778658a2131a142ab51078ffa2052882c62318a91c2685b8708a207189432b50ff85de1c5287ec4030b412fee5fd899aa1eb14ac29789789a5f34bc36250f38d561baa878c5750c6a17ca5fdc52d17f51c6638c84f0a1df0c6c352835aa1d302fc06684c6a1cb4394290852b17c943965fd851f1841438e18d82b4a1c31a7c35286a116dd437e0ad8366a1bb15d431185f2a1b7436c294853117c9436e4bc85251301436635286a3166941168228492a1af1a7c82b50d58e46412283fc6bb20fd3cc679886eaa19f34ac88750cb8c56195a864c41311dd431e10e869f218b423c88750c38cde32fa85fc6bb0b121a5285dc2dd051542d62cb90b39fda) (q (ReplayFast.packedGroup 6 0x46625e3cb9716b20e245e34be98d522fa2812c05b2049029e04e809b014d23ce29088f2a5133f7481c8fd89aff025c04d8d7e911b12ec4464e898c3a3a22943c027003204b215bc09701360ada916c09701361b6c36e82b8840b00dc102922ca50b2e7430352839dfe05ac766528182ce3a625f2c31d17c9442604e8099221149fe37b8ca2a4fb12e42034dab819a032c04e809b1b5549ee6e9846a97170e045c5527989b6154293bca23144e3b1c50f50b3a16638ea93ac6250d3e1b0c8a0923f106949ce04d809d016549c61c1822d056549be34c867b0cf21a5c2f582670b9949b61529060a4d703cc027526999e616bc10a823f04e5499e34c869704b217aa932c5cd0bd5369e0e68cb0828704040e2814299973fac6658da6a4c7338417e526183fa080c19b4cc58d4a331483b525f8ce60cda92ec20523f116a62d485949f0308747c0522783d6489a92dc271079549660fe92578582091a92ac72124a71c44009525184ba09ca927c1eb1901493636c924b83ca15aa924c6a51891491e34c863ca48b048c4f15243863a09dc1be511fa23e1bba920c6130b0a1812697c5750c4634ba835c3891fb20ebc13a906aa47f0ba48d7478184ee1e0291ed175006548ee10e908ea473039c668518981e607c2558d18900650c7e18f8338955f2acc5578ec715610eb61d682c3119d48de36886e4a46b38f429590b2a4670e541918376a46318942f94f1b8b0a3c6a917c76b0e221d0a615c10d0222154a320c6410f4d269e6158523134d4606166824a97b31a148c04b7f97b22dfc1ca8b3c8007127c001522d81be01f2915c4a5086148a607d856aa44f1be42b54d259a4a196a150c04105360a843a1522586fe0f2a7b7cf6f02ee05ac76a50a9a152068a208c06908221fba911c1050285488608281a2a43f191c1438604a43b3584144521b83a203e290cc037077d485e2428550a42b0a5c15f82f49d7706e475d4447888e1d7a909c03700f52aa6234855086f30c8c1bc4a899512407c5544f7ba1521d723e0c1ff052a1f02089c1131ef504c60268130a423057c0ae80c3003602328fac60f23e90d7e032806706bd483e0758272a41b042c0ae50c382a2066a847d08f0cda430a847d08f0d89481602e823ca18b45b4019812706913d0634986870a292afe8ad8abe9bcb1a6c7a047e58aba068c85487e4978b1b3c3088ce2972b195c6f285948097286c02590c5178a29842f28a5f14b61b8c36d862b241a0ba418389bf0c36184452c8a5d240a2e52906c3c324170e1c7f7cec7108221225e2c04b0c36286c0258fef14b2185c52f86c11789431602586171436012c7f790c4a4131eb43775205900e445c13b8a06a18b297c2ed8bc50c3629625e2ca610d3e1b8c36d910f105a3f7c86289bf060e184c1e18bc514b94316530910f105e1e7434f90c513b240a472c8693140e27c485c819f24053fbe50d82150c3629649028a5b0bb6298434f8fef0ae2184452e52058dc61b6c6f68a5f240a481e2f28a609bdb18ac679871d1fd60e1c40b8deca40b33cc3fb8835221d1eb61c387aca407154c5255201898e11d424951ff83c647961ce83c0a3b70e1c11f83689cb30dfc0d848418c5647fa025ca1b1cb220bc41a882d1fd61c5c7ef804b0bb61bcc52d85e114b2476c2f28a5f0c563b1c6798659070e0ba41e183811081476e72c882f0bc229642ed8a5b1fd64792025c04b14b2177c52f91db0c56175452d51db9436012c52c8e590bbe1c8c52f456386fe0c3611981b08097286c72c88350e2e0c3452f804b0ac6195a897c4810aa1158e530869f061a297c4df90c513b2158c72c882f0f3a1884312862b14ba296c2c28605140e09d43de8377070e0e544f8832921331aec1b445638ce60c64897404b94360c3452f8a610d3e396441687951fbe20d4417879d0f1a22344458381060e426477982b304ea476c52e8285140e012c1d18ec715f6188452d89d90b0a1e9c67281b1069e0c64343832d13e2014c1ad8033047e0f942e6404b94360e1c1ca89f107821c8c3158a5b04b209cc1b3804b0ac547fe38b8656a3b718948d75099842a08b4901430d9cb220bc3c69099137e476c4ec830d042a4464503430da13226fc1c0831311163bcc15980a907021bdc18683c30962381a8edc38106261bdc11691d910460f0c0d881cd05ba0ea284cce59105e3fac53085d914b61bdc34f90c519e6276410a90290d1a328a72cd1db14be443c53085db0bc217a452d8a59145a15bc3158e5905d209c432c881710323fac400859511de0fc42048deb094e3ff272cd1db14be443c53085db14b618ac2f08a590ade1bcc84c89bf23fe481432c88412402165c1bf87fb140e27643c99118908326fc10e829b052a27641bf9029069e0f0c1e5832b10821f9c72c5205902e20547f58fdf19e63b1c10e838713b20dfc1e151ffa3fe297c8edc5e523b547fe8ff8a5b042a18ac8878a610de6178452c8cf30e3a1fec7f583870f26205c32c82e907860dfc901ca07223227628ffc5db23b542661c0830723fe296484c821523b648062ed86f314b60f0c1c3871d0bca297a38ecec70e3a33ca84cd1ff14b20c1c1c082bb221e29842ed86f314b60f0c1e586a70ade0e1c07681cd03e235b451e85e50bd2297c5168ec70c56104c84c8846a3ff17848edd10f14c146be2b887f71016) (ReplayFast.packedGroup 6 0x135466d85c70a254cb63c2825d05c647d2376c38d0dd94cae0e883bca6533854593c5c719b52a3e5478b26a64f0e348f441478d0e19fc3468693028d046608c81aea6471a9434f8b5896af2d5c3588b74a62706d49914d3d81f634f28acc1c722b14b4e35393128cef06d433b517b859a45ea93cc47724f1485607192149f1f125c7c7424d81fa093209dc6f302754ade36792d281e701ac079439f8c3e4ada1b1c363073d4c9607e85c2a547072c951521f8b12487a909c0df242537f62558dfca3fb05a48fe4eed89ea3bb28fdc06f23f5213e360884ea583118c96046418c1a19028c9c3312325461e3069186a12f1a8c84b4d0781c6341a5cdc01b1735467634d919c9c931b44724484f8d3e213a4bed30512f94c8e07081dea44706f491152e180ce1ca4970824320dd1ca63e3872900f14c861388f82a2b30b448ac531f83a2345a5f9c2df0c022fca480c68512014be637992f8a63b0e246c14179827a05e298dc3951f69185634c8614a633096c1094d838646360a98bc15b23ae0582695cd2b0d89451e31583a2a03b058c80e50a184b20d9a832c6a71b7104ee35986cc827304ec09c90a09a7b129c69e4d9b8a52451a639c19f19b531c6894919e98df18741c0830720c90cee2cb8d9b067531ae7b98e6d052e3e12634cc6918d618d46374c698c4a18ac6344c6d98da31cc3118c70a5074a0c7124fcd811e018c06f8fcc849b129c1265315a18a04a482653138aea18d42d75311837606e437640f981f21552987c5850b120a42260c5490982152a986c47b0aa21374096805b00a63802985c52f13194c263048603260f0b7c3284ca38df2328a6dccdb90cad2e563158b94a60b14ac297852112ed378e0498de2a607016c203433b863a0cea980c3a11f394bfe77d8ec502d6383a97ec27325f70b8412e52f986fe4bde1a386870d993b9e77387f08f5f1ebc1ad50cf8c56433a7b2c1e91ec94a7e307929ea5eb0c8c39f52698ade21144238feb100249a292fc21d1fd61e3492f8596a5e74aac978c68f192936366c690489ecb0c441e5467782e23d92153c56f0d5a19da02ac57f2556186c94f8e0100aa0a9c6eb52ef8de60dfc1e2519580e24652976c551035d347624d8d1ca03b016c80e8406a5d7027c14b8dcca5d302bc21552e7803a00b409647d7818a1f5a972c05b06694b8e3129116a5c3127427e841c81e703cc703439f83a60b841cf52df87120e545de52dd893211aa96dc063058241ba96cc0bf019207d296bc25120b94b5613b90dca033044480c400b80160d9a3d0c5f30f420dda969c613208142fe1948de5217d4b4663b823725654b3e057842ea59b1bd466b52cb96462cd2964c2d905a634527c9c6111f251ea633c86810f514b1e0188289051e0b7c32452c183224a2a656c6171959335e3678cd6a08741dc82190009f570e0c8b6834c98870dfc1a74c3786fe396402c904c97ef0ca4094834a93270ca464643158d461a84352869f186e30645ae8c4317ee264c0a885391fca0c525fbc52f0d3e1a8462185dd0d3e4b0461e866d17ee0fe47d541798d9205e43a78836a58b1b7492552c386524172960c69f0d42175462152bf8c3e473295ec383045a06c2469c37f0652396446983c2a577048c4f052b98246275a8e3c4530b82333a291c52f0a45308636d86e30785148e2918c20930326044cd4dffa38e4ae473d81751bfd4ae60b781691bf14206342869306d538fe71f8e410dce38da7b7c5850afe17aa5cac56f17293ade1638eb69d7f3dbc75f4373833e0dcc2ab846921014ade36891cd8d36473295ac6230cad440688083a4a56718742d04751a46642e413d81a38ea2068a6bcc395064604f42948d78a56342e40cf8552a55f09dc91952ad8ae24042955c47b188d4aa636d92a79bae124a950c6910d060da269ec2e51a7925d60b1812f1e41258607492a092ab25544ba8391072a2582846c37f209934761e88d1c99a3117c32884ab0c1105060a0908d19a14a962dd8d3aa54706240ad52a1858a43aa03ec0dd00f94a7e2bf85a09fef16ec7fb87410c9a17ac1f4860f0b4102c607d865d094e02c25fdc3dd17f54a760dd8d54a0e303f483851918b7a19428bdc3570489172e2fe80d28b8b17142e58694a2af18443d3507185b241c287ac0e502ee01ea3abc3e50e81093633084c6828f358414840b188c21d5a007c1d302c1002e13283c08013070c0328357001243ac0588cbd001e0932004c0090016051a810c1152321342e0dc82c30fdd1f461f287d08f8b0f8468545b98b7216ac3e290831dc5342600d8d089d6f024c75b4ec3a042092a2dcc5ab079e127c20e41a19d86455c0d045b58b7216d25fdc4490e812dfe87a8bfa96fb0d1c826805902592ca65bf8bad07122dba593cb6b17a60e245d44a8f951e2cec1ca8b7c951f0e441c68b268a132dfc1c8838d1651141628485050d292a365468a8f153e0e545594a8d951a2a741c48aaa92eb25548bd897492ab25544af4ebf9e0e38240b78ebea537336c5254bb596862ed294ccfdd16d54a5e35e8514a52b248409189b0810303a404052938396056a687c0df1a1d4a460298132a51f016c09950b7837a42dc0d1524783a2047202bc057248d0046008841692af24d409189dc92ab25544ab4f399e722792829c58520a54a361c68a06a51703dc8e851998722)))) (q (q (ReplayFast.packedGroup 6 0x3641d4417f83b64054073817e9d6302647584f298db21b841e54e4d852a3932775c0c907493ba635e85171fe21a2c349898095631a8c99149819ec62ac2291c523130137966f284fd09ee3f0a6f2cfc509f23f221f5c09d07d64c5226ec6d10d2a136e26e84db00650fae1f58de49db723e494785a09d831b1441788071a560a542f94d2f8d4234ba75dc57f165d3ae61c083830f5e288c53f8a0f1fe6278213dc201058e09ea754cea9037a06dc0e18eea9d533aa40da81bf1d813aa675d8eb89d0b1e143024e7fa50238926edc3831bb5315e6298c569c2b059c7e64d098f7a41f41b4490b8122242a65bc4f7244532d60738063058a127c8374bd581be000a1acc0c301ae131a0d0c1a106b2284a566d05b17aa437255acacd0a562ad2646c06b009a48f2638c4d50a2931b604585ea98d34aec49c45fb8d1e17ec2ab4c4d8bd2152208cc3bd0232033c93c916c80f300e4072817100f12f96137834e9733024c15f90ea96b703f42634b3998d231b23dfcf8f0f7e47e2410c4f509ee3b6a3d7c8210f5e2d6c5398b3914d620845cc857114f2190423d8a5497332ce453583f900c2291c265838313c6284418e8b990b512d6e59c8a6b1042018452384cb0706278c508831d0d5a15bc38787f10bce32dc51b4b398bbe20860308a47173229844108a54965f08bc959482194fa2e8c51b8061148e132c1c189e314220c741c08a25104229ac1fc8b5b0b5215b42b88a791f2618846dc8a809043229445488210ada2cbc59c8a78965f08e493c92ab050a0a0c019913309ba06a464a482180c2291c53e8ba3146e132c1c189e314220c743878821102a200c5978a790afe2e968e78f92965f29f477b8b2e974712dc5304b998d522a025c3c2850b1a3d9a5adc38d15012ce62b8857514d62cbe2ea8a72964b11ec8ab4b17a5d2173258ac3310dfd209e3108f928f5f179c51b474b8f5e0ec2059c403090a02cc0194419811614ec86143798cde3ca21b8d19917250c1625384c681670a1405940758dfa1d8c111406180c20dc4525406180ea13ac58b8419060a0e2419180750e96344c1b884f30706209c58a83390f161e347ef87950f361ec47ec8379182e31343558be5165e3504653913509420b2c0b68060904f2c5c20c83050dba01d428e8389104e492258bc41907061d2c1b88075164a2d7436e851d0ad6075c2758be515d12be604b82b095d70b941d24929876244a48874873870244e457c474b90e615740a880750a3a0e047a0874a90e701d428e83810dba15ac17d8157039a3d0465847ed8d221a3c3a6c1550239158600b802100d615823a5cc8d20ba0b841d246ed8c8e1e9a2e2d08105c22402182c3711409017602e8b9883430d64182407586e206842ae90790a7201d477c4561826606622aec539258901d60d086dd0a72492c68f856b2452067c0b1837109e60e0437688730a32402c2ae84a50b8a3f447748e070382488c7bc874b0e9a420c3f683a106a20e9417082e51ebe01d45c38fd311f618d42b0487382a20e822aeced509e6058c0de92230e9a1fb42ae8fb88ddb068429c86ed1f39157624c855c8ddb068429c8371070245ac1ac8a048b8b1b8c86983e5205612dc14186050c8e22f21acd33b144e0e544f441a186e20e0c0d089d685f748a417d41a18dba1b5c370838107060dc43768a57125e1b8c2e292290ad6075c1ac81cb039a13cc09781a11432048c5f241a193fe4cd473f8ea91d0a0e440d0482783ae15aa376c3710706275c1c1853706e229544978a05062a4ae482c441986e20e0450c437187060e0499c882719b60dc420c85c50a3a289c51289ff13a224a418e812321ad171637086d70dba1b8c914856b03920d6220cc8270a724cca1b8c82715d614e428e8cdb033e13cc1c185c508322c5c0918370883317144138aeb0a7214741c18cdb033e13cc58b841906e327944e7887710e641241c686ed18e220e482884a103b2076c3db8371058a44d220cc82719b6067c575851d0b8a171c29a86e1167210645094b39a092435c5ad882f0cea0c6418d8a010fb213c44f383f90d7a39248438a08962f24f44918b5b124d171699c882715d614e41c1853519b6171c1c084d515022c5c35e8cb50b8a385258cd245127517162e385c5077a07448504b17825e0e845a1893b1d32171c766933102ce046c6848e2495d74ccc41348c195e642e457148278706276450388c10d7a0e0499c8a6314c2286c4f891e70a3a209c275901e918313542a984d50b8e146c28a8453118213542a885c70a36145437086d715d52be663e82b08b8b1b8436b85c495d70f9425485c7238e20cc9958366918313542e385150a3a067c99c838311822c5c58c8aeb23ce2be2460c381267214745d18b39174a2f3c5b188c120723f7259cca0716b6479c59c4ba38a3a135499b8ba2a67b0e241bc5337a66e29845ad8a62a6770e341c489fca66f289499b89e8a51b4a3450d53398bd22c9c35a85db1c2940de1de90370355144e26a851296b72d6c9934c7198e241228f3c6ab0d8e20bc66d879d23cd4cde35286c7105e289c3ce92b0a66b048c49345138a261542999d27904fe12dc289482789aa1b8436b878b0f2a329c09b85511e82146422788268b8b17141b653319d323bfc0b28ecca65f099c73e82b085930b341648f3aa2f707f4917917a8a27) (ReplayFast.packedGroup 6 0xcac6f2485f8646217a86bc6a30d4a2d4a1ecc57521ae0f62899c78b0f2a40b2898cbd318ca2b445d4912984ee4a226d2c6a50636369286bc4e720212e9e6918ba6a1a7063c1e250d1818e0c5a73cd175025917d613b92431cf217d211ac4db0aa108a611a822900652aa655490749fcf100c7f34305a38a0c12862c1e50329131626284b5092942fe0a78366a12b1af48dd4e57832e06640448e56a10f38b475081711e0d12fe25f84b101b507d606380d703e93c6681991749b1b412441c87b7105e1e741c68d8d1e3244d2841c52f0a42261262ed03318b941ce1468606a0e3414c1b6506f85ba4c3a82cc0610571414e194815b02160d225f3c52117cd2536297852b1299253e290852f129d40e6290930aa04304bc7505019821a06ba69ecb7d25ce055469e41ed83da0c441e04c4b8d76096480a869b17ee312a80ac331235133fe88c8cff22692f465e886ef17a53f4e194908d1fa6042c1b65003829600ca7f8d19323412fde1188bf69fcf236c4c04fd3918a39621e3c6f903d60f1a26bc4d70ec93eae086812c9e2707ac1e045138a2636f625d8a2c982713549584c0f88d209fa434c52f10d12ffe13b8eca97df09dc9714b89a2820a549714b45860e483c77948818df236f2289ca2b0a26304c5ff8c0f169a2e443558395168a1e8c4404b4590961bac76386ef0c4230145928c0a91030e5435590b92466067c13a8cdb25e62fbc60584cb0dde15c497a88448a2728ac7d58b89110214742908b451e26144c5f64f13872a1a7c7e987a310961bac76386ef0c423c4a7e9d0b9033e336c6e74b458a3a144c5a24b898a3a14845c4851399b609fc28985c707ca1462440c51d17262ff42978881244e25fa7d5ca01147227ac51a839520a21884824882d1fbe1a7c98d86ef1e2728c45928a329a470e54191869f22d23f74691882f105a20e467d81bb0f3a1e543db84a124660d6c89a80e91d6d22065a78bbd0a423c4c5f8882f19b61e744404f6185de20427adc6250f9d3c4e362910f0d4a2d3a774c2ef22851916322864701b50dc61b88ee916653bde01d83be9dd30dc496f8b7686e30dc41c49199169d21b643687a69ac335841474ee184ee445a75ec277166d3ac617f830901b53a0606290029cbf072c0af4e5b818e035c0f74e23863a3782703c1d30a352c5e3478693162d3796973834c9b9f28dc2908a28800300047584d3d80023ba226ec00109b9136e00084da930300044c043eb80020faa059c001016534ae0008d3c9a3f000498f4d1780024c52180c001060133ce0008faa994700049684c77800240622c3c0010b0d1d9600087649897000485f4bd58002434a3e2c0010f892e160009070970300048bc4917800231da489c0012391244600090d091fb000486248ed8002396a475c00122d9239e000913291b700045c248c5800244c245fc0011c0d22960008dce9117000468b422b800208aa06dc00101b500ce00080328fff201c3ff48878d3632b2442d23b13a521b63cc85cc90cb15bc356913690bf09dc3d0485b8b0a470242cc61f20811f3e38b923f0cb11c2e40b910a8a5311ec90d85548923274c10e8a2e8283000438540cf80024512038c001044e44c42c584dc80df184c372406d81ce0502035c10b02b50086810815a800322142f48000802f15d477b40018002347c44585351109000603680170042033c294812b00023d8403584911bfd000645280cf0a5221648f188bf000201bc0368367070e21b418980cf00e2219435d85cd0c421f3a42cc85f0d46216c45f88590636397c82b452990da00041bf852904da0d3a435c2cf17a914a60678f5a82f314a40bc40cf911621b400080cf004209b4435902903561a4c2a9888690d73a04435489786fe21d637c81eb078921b64458875114a21b444248918c36328a436c00106fe01c4037806d00d6178c2ee827311b6225c10a886d06921a4c343851b117e1b0c4178feb1121230e3088ca2912f1a7478988c291232244679889691871a9435091ee90eb21d4452888511ce01bc036806b11860d9c13985e7070e178c2ee8215211e244c48b91471221230e037806b04e6178c2ee82151186425446248e7914a1a94362882f0f1a0c6c7f3833690db000401080170df204cc096837f1b7921ae000806d00d607ac0ca486982464162432c86b10d221b47da886491cb185c93f48db800201b403581eb0a82066a45fc52f0a42217a440c19f267921f6311910a90a702540488ebc8ac3018437243578d42188c69540059bca3b82000c001114a0014429888b11022214037806d00d615040cd81d70ac222fc29088e51daa3d2c1ab887c917f22142a0806b00da066c03888bf1702236c47e48bf83ae001444284351102492445f456180d601b4442888b0a82066c0eb8561110201bc1b38f13070e239449491ea91cb1484625456180da1582470d1f31da900160b180051eb63d82002c1630009034637a8fd080030344000484989961ab41fc85a8800317942f08e230bd2220403588ed0d56000447588e111ce400442487170cb20ba42ed926911c9239e038806f0c4218ac31288e520a6239a476c5e911d9388e2f490729c4315bc209859519da23ba70fce1f1c42388a7e8c61923993f267c98fc58d1e32127bccde51dbd3d9e13192649ec7180c30482df2439051e16e81469ebf)) (q (ReplayFast.packedGroup 6 0x4b8209cc06502711cf6033873c9737018c6884b7d81ce4b6a256c4ad1fed1f961948b7c820b041485b41c183821f925c4c0411d59172e17492ea859b03a46854009859a00221f6c3ed0b95269e84189a680070b3c0014b839a32328a00bc6ad002d0fd61fa85730b292cfe2ee800d025e1b042a58ea10baa39c48928513167e1b225b0c9d113c2319c4f246658cca38b25aec05320892bae02d8bcc952f48340ae832d1935265e1838ddb045a2bac5e649098a4214bc4b147ad8d0a2c5a006c00d152e1eb46728ddb045a0c1c4118e7d028e09cc0c683c08f5b2a5c0068ddb02520e0c30f8d7f18c633943438693257a168c3d684291f9e3cda3d6c5dd001a4af42ea86c10a2614ac00692bd152e175436085131bb604a41c1861f1afe318c93c8a0513de2ac42ec8ce506321b0c41a8717121209d44cb87ad14d1265e116899710452426361882f0f3a48cc7ec89088153187c0548e4e965730ac0964aeb80a601349978272952f258400648678d721a4443388ea92c3187c11683831bb633941958bcd01560aec15c82ff052124265e9923d17b9238e1bb8a0491ab443c7ad8834801b17542ec800c8c771a6c972912706690036006863b121223541bf8e5914be09b444048d59212238c31d47c1905e1e748f1463b92121aec194825906da2cac48483290d7609641b4836d03a6003434d91010c76056c7f8810b0ada327c10a8989186242d4534463b8bba1f021fbc6c310721edc4168d310e1e0ff41fb8323064a0c9c5c188d50e0a45a481891430c764c444b0470f8ae234c4272870e921300348aa86c10bba144c29586c3105e1e741e347ada46a29da1e3ca0f14ee27e44e392af14fd00362ee87ad0d760ca412c836d001a41745fb88e306fe396484682271bba06140c183c70efe0fac34d877f066a4aa41369224878f1b0443183c721c9238e19486bb04b20da41b681d311c6327c89c818304e5238e35d825906520da447188e981963baa471c3290d7609641b4836d03a6440480a8bf7189623142c383e715d61732431c52b0a422fc2006c7ad06521aec12c836906da074c1c385dd0d3600345ae837f1cb230dc8298b9b10c6414476b8621152e242461b82590d763f4c2c3886788521732431ce59042a0ca435d825906d20db40e9837f20a61a7c1c3851d11d2238c2988867223e218a474ce59044e30dc8468c7716c1238e474911f11c52d8635d82591fa610a46fd4b5d801a0ca435d825906d20db40e983870d3644043e080210226056c347856d0216327c982821520923b5c4178feb0aa6165c61c47c186521aec12c836906da074c8809139231e0e943e080cb130d003619486bb04b20db40068b2b86fe39645cd8b7c952f1b446b484d50ec9003619486bb04b20da41b681d322021a6c89c918f074a032c3e08215130e00842b69305001a29b24c3c3290d7609641b6869b02aa3f5446247c1993e474413947ad8bba168c360851316561eb43e0837f15622a5a1e3c3c717d51f064c3852b0f8227dc5588ba707f22834691915a930f2ac44c3837f152f14ac36188350e2e4914440899785d2196a4c3cab10a5644c48cb923516e11eb659585dd0b461eb44cb49839fb627123d6c6c10a26260c4c38a9706fe1be43d689f7148624dc6bc8a0c952f2ac44c186c310721edc3e08a9713062e9c1fc8ab11ec1261e4c18a7b16ba29b23d6ced70f5a45024c1c5250a6226344b189591282260c4c38323072a09dc31285710f41265e59585dd0d82144c86d8ab10d8620bc7f58b89132e2d8471e8b5e932f47cc60f8ba11af2265a5c4cab10d8620bc7f58c4f1c7a31625aecab10d862cfe940882e8f83412441788070d3e3b5c3129141151e2a3488b82f11fda0bbc13b87c09657177436085130a562cac824882f1fd6201c59f89f7136627cc5c48d80967f4124417879d23e628346098a5096572cac5b88b6b16622a7413b8b5d181e3332595c6a50d8620bc7f5879d24d22b445d48c6504ee0c8c61e8c7306f92a5e5958b3f152d2e9e824882d1fbe1a7c5478bd11dae2e9a8cbc6a50d8620bc41c92810f6e2b6c8cb8bdca5033fac71e52699c7a29ea922cf372487292c1bf8db5239a49e4631523f8462016c1a7523d8d8620bc2b890b309ca1cfa914c42922d52cfe59f921d85de44d28cbc2ef075e450c8cb521b871a3b5a904d279149547ce35286c323df20d438b9102a3d7189440b8845241219628adca212166148450b4f618d8a20e43db882d0f2a34c4510915b1ec228328add0391dd2456a7b0c6a523d64a241c491dd1ec20eba5e8ca8f17a146a601980db03ca46a2631c8eb18c53cde4f88a1b140e1a941c483230d8a20bc416879d0f2a3f6499e8f3723b947ae89483891376360c4904ef584ea3bd2212c5350849479e5368c678c4a45a2631c8fd005a033a62fcc6318be319c48cc63522d1245648c8bdf12292c6e58d89dea3c727e453b89c7144623d450751cf83d6225c415c82b03a6066a8e6c2310252310a8e4c521147d109626a8424931314842978988a38f14844f651c183d606728ddc381060e22028d4c19d0216066a854cecd02de389279bcf3706ba06f408290a90ed52ca60978e711d4114262848b28a1af1a8486b51998a5e26a2898d13116d545e699581d122db04d41a4516b8d2614428a2c1d30a3144de06281f09bcb) (q (ReplayFast.packedGroup 6 0xacc15c82ff01d600044ba46198d9220bc0bc8807027227d44f7827f08d237cc4fc455f82f227c21abc215045e36044f94327965a2db45b9821b871a419a10bc5dd09fd05e610b8327043605e435286c3106a1c5c4c18a7682f3086c10b8327027205e4006822d00c21a9436188390f6e20b47ef882f0f3a29dc30f906b175619ac5d843278976085c52e41798d4a085c0bc86c2848b3c64096417f8bb205fa10dca21042f1a942af800d064e1b0c41a8717042e18641228c6714ea21f44e54217864e157c00682170c3a18641228c6714ea2b3410d83568c330c9c2af800d0272288c50f88231431157e10b86370f9e0c9c2ea86a50d8620b47ef88350e2e20bc3c6855f18ce29d430c887d1361208e60789068f9f18dc35286c3106a200c417878d042e04e411785d500c205fc3e78c6714ea178c2d747cf98d240fc4f046378d4a1b0c417878d13a23c2c81f4619863640fc89184e7056a26a22afc55f207e448c27389528abf2c6c8008b1e89ff117c7dd43278bbe085e3528217064e1b0c41a871709fe157c0068a1d14d2270443e8a6489ff1a9419386c3105a13fc20a870f06462d84006824518ce284a27fc32709fd0fde35283f717650c9e193855f001a18dc50e43278d4a48d42f38bd0842f18640068327042e18de532891914d91866193855f9fba20bc3c68e71207e276a193c2171fba20d409c80610d4a48d42af800d17a2179c30f83268abf10547ee86a5246a20d403089d30c3e179c4f087cf0c4617744ee44159fba20b435283fc842f287409c80610d4a105400684ff061618642f386c3105e20d47f591af1c7a085a27fca2323e6289a0bfc5e702fd105635286c3105a27441fec31b0e1d0c9e1228c6717b61f3a122ca7f123229c210bd0a7177905ee343916b084223aa09cc13913ee04e45218139126e04e40bd800d21ae1b0c510882d0f2a4c74506417b827227dc09c86c902f320bc3c689df224240fa09cc17b02f218dc09c800d21ae1b0c41a8717042e0c9c2ef891521ae1b0c41a880317b9080e26586c3105a1f7c41a88030aea105484b8413056a13fc31a86390b62232410181c5048a157c3b74327842e04e400690d70d8620d4401882f100e18dc0bc861d0bbe2f745a38b4b06ae437410dc2e904ea49c210bc139001a435c3618835100620bc7f5863702f2085c4f58e3d09762d7a10bd0d717a248d45b2417f8c320c2c5f841398c6e05e40bd86c9106a1c5c19385d50bbe435c41183fd122a05fc577895d027242ba0bfc6c9106a200c00b8b6f152904e626586c9106e1d3c41687df106a200c41787d915de25744638b6d1532048c2ba8415212e104c10b821b02fe13c431c88c907e604e248acb47152221f45a548238baa177c11786c9106a200c86b8bdd18622d1a193c6c102f20c9c59f85ea864f1b042a585d921ae0c9a31bc17902f63f7441a8823122a0034490863712d629145b48a4092d73f7441687df106a200c1aa8a0b1fba20b43ca9129263a25121aac4cb0d4a0d524a8cb8f171924864b089148c6f28d431b8a30922b208c0bd8fdd106a1c5c40186a50d8205e42a589150baa04bc7508c6912ae21f46099294922b1b040bc854b0d4a0c9a411c5df1fba20b43ca86a502f22f4491a8b66864f04bc5948ea1246a0c9684289d282f305ec0bc8325001a435c36188350e2e179c193850193ea26cc43e89f8864f179c192800d21ae1b0c41a81790706187c2f189f513f20c9c4f943fd96aa2d4c43e8a92864b05e44f68179124a1a8c4e6886913cd05e60bc892d02f205ec19285e70bc600347ee88350e2e0ff45208a4510fa26ea1fec3830c3e29145208a3f064f188c3e7432582f23f74417878d224627520bcc17b12a200340bc85e70bc63f7441a87170d4a24e449a893310fa34bc1ab8fed124209d41748215104505e62f3817b12a2003421a85e302f2226453284cb1fba20bc352857121660ff439f84ef064e0c945cd41798d4a05ec7ee800d106a200c4178807187218dc48a8c5f0d4a04f47ee882d0fbe132c28088c9093a20dc3a790b307fa13bc0bc4951899625ac2ee85e312de2544956899e92df15d4808892292a72694871895292d7179c2ee8fdd105e1e3489189e113ba18de0ed8fdc82f74364361882f1fd618dc0bd8b331c7a2cec2ea8b33166a4364361883510062cf400b85df168105ee36090d90d8620bc31b854b1fd625ac2ea8bd112de05ec71e8bbe92df38f44b7496ba1b21b0c4178637106a1c5c7f5896b176e2f0471e8bbf0bbe2f0a4b5d0d90d8618dc41687df106a200c61e897112d6132c1aac575056a104c2d88355119130f631b86c10a9605ee0bd92111b3518de2ee863697874ad45e146378bce436450f8a230d86076e41a8717256905ee6cd815f241a072c8434179827a05e40bd81d903b6339a20ac5750c6e10542d64c398aea18e48f64b9b8d8620dc3a7882d0fbe04f40bc850302f6076c1e78b9a986316bc5a54b6f8d8620d438b910b0c4a2dba5c7caa110fa2e3a609c22f0b5d2fc615982bb0f0a483a5eec9f913da005c4fa4b698e2e200c3118017221626ea5b3c933147e287498e8a088b5f15d4697862306ae09d42d782e9056208fc9074b6596d22d945b3801716a12f46360851297531b445cf4b578d462d5a1f6c68f07d9230e36788c2974f1bcc5c54ba1893a) (ReplayFast.packedGroup 6 0x296c51e8a5f18a6298c2ba86ad0996104c6e291eb0e7e3ec43658319259d231e31190f690fb2d6c7b683ca907f063c83647c181b2331a325c55714950aae4ef864b055507e61a3834900b207e227fcb3909fd192e2f48a788557288432582ab14f214741bf86f31ada40ec82592f90d0e0d2441191cf17f2147c60f42ab94f21f041554823831a35da3e7ce2d08723eb2155c37f20761a1c1a4812925f21bcc0b18f6519ca09b4131826f044e02b47c183c31e9638b473482ab21763dc23e0c54314b91c3e7af84c68ccb0fe426585a88c9728842748a788c6f016c981802f0259174e80d8f6c89d313a452e42378c9608dc2d7caeb069d15ee1bf89968af33024606453580b204b4017842f1f5a178413784070cc913a653b85db08be344c2718a97148627dc49b8a7b14de04f43158ed889c70dfc72c908d06521adc3f2810b18b50fde295852117ea2fb41e4c6bd0a720544638435586aa2544312910b154a005c55143579ed63e6c2f785bd1f3d0d565c98b97175a005c5d943278d3e189476042b99346005c4cf4203a4f2236a09cc3c90b0e2e0203ac07513ee01d415c813913de09fc23489fd0baa1a7c6cb880720ea27d209cc35500ea04e425b91c713da27ac3518203064d04e603a82b90272471c36488350bc617544018bdd13d504e603a82b90b9e2ac4362882d13da27344f389f5099604e215cc07506ae0ae44fe89ef04fe11a4887882f100e41d4193c00d13e90ae603a89f300ea0d541ab89e915621b1441a882d0e2e3f7c15c89b3001a27d443e84bb064d0ae61c1861f057213a44fc927513f90d5e1ab807513e50d5e03a835506ae12ec1fb89cd247626ca1fbc61f00c227e446a89fc86af01d41ab86a313d90d5e03a83551a620fe425b89ea86ab01d44f8434d842a423a09cc57523c103461ca8ec680eb034435280750d8a20e43db882d0f2a3f7c417879d0272058c5068a7b03420c8c99e8fd9233e364c6a0913506ba0afc07484a1107d034651080758d4a03443628835105a1c5c7ef8075069a44347ed89ca869b138c03a86a50f821b1203ac075027201841aa834d00ea187c03084e30d4a034436288390f6e20b47ef882f0f3a0fdc88689e506ae284a1fbc9e10d4a1b1441c87b7105e1e74662821520d6283a1aac07509c6034435286c5105a3f7c30f83f706aa14d21fbc06107ed14d6534910d14d90d5e1ab8cc489c7177c25d86a50d8a20b42bd8a5887ef1a9436288390f6e20bc3ce8feb14b2281c1ab8d80869b34641a68129024e2e0c2018c62869b08dc30f834d07ee1a4487e43f7846e34641a68cf30d2208e21c7c3bd22d9034606886a50d8a20b47ef8a23144e06843774355a46a12dc5e840d18976286a03ac6c100ea034425b852b1b9d0346360838f0d4a13a460d40758d4a138c362882f0f3a01d406891e318ce284c89489c718ce272a068c5df00ea1a9427186c5106a1c5c417879d105a034429a870f0646478c7ed89b481a312ec1aa407580ea1a9427186c510721edc417879d0706034411b861d20d60fdc5098c67141d0fde2ef80d180ea0d5435284e30d8a20bc40380d10af2132c29a857117be4bd45098c6707ed034637a80d11fa228141d083891b5d15e65228c6714910d5603a84e306aa15e45039129137d15e630d86a50d8a20e43db882f0f3a0e0c11b906b140d0d5635286c5105a15e41aa857b940e0c8c38745798706187c35286c510721edc417879d14b2281c7f68357842a41aa1aaca0922522b2203ac35700ea15e41aa852b0a422c1a1aac5d306a915e603a86a50d8a20bc3c684eb207d0e3e2f190e480eb0d5c03a85d506ab1a94362882d0fbe20d440185e313aa274c1aa89dc80eb0d5c2d784e3071e12dc2ea86a50d8a20bc3c6903f198a01d431b87ce80eb048402286a50d8a20b43ca831b06be16442739011056a15e42bd889900e91f3e35286c5105a1f7c41a8803148a28d41aa8a708c6f1a943628619906a1c5c7ed45af93b20d5c35286c5105e1e3481f882d0baa296c2ba84e721250e3e2ef8357871e0d5c2d78521161916be35284e886af0d5c8e444158a562f9a1c7c4e3071e10544ed86a50d8a20bc2b890b309ca4bd44e74415882a12ec29ad1e714d10e3e4ec841514b104fe1c7813f06b90e7e68c8ddb19ca192c094839e89c714d42f185d50d4a1b1441687df106a200c271455f8ae23fac39f8d810632447229aca1d0ae21a94362882f142e1a9426592f513fd0ff635286c507fa20b2271ca15142e0d5450f439f880623aa09cc139073e24da09cc139073e249209cc1390d820e7c27185e310a1138e1cf81390d4a1b1441789330ae234c427192f5124d1406290892c86af1a94362882f0f1a0d5c81f439f8a5e04e21abc4ed1a61034636880d085730ae44f8417f8a9e14420bcc15d1e4104e60bc89f702fe17540bc8357027105fe0bc835702fe0e7c00685350d9220d438b85008a6b05e44f4439f8d9220bc4e689f324be26ca1abc4bb0abd05fe0bc835702fe003409cc1390d9220d438b89f513de09fc95a84691d2a2dca1abc17f0abe05e415cc6f5073e27ba0bfc6c9106a200c0bc813905720184117817f0baa43844fa85e30b5e27e215cc13900c2157c0bc86c9105e3fac403835702fe186435c89f313de249430f80a904fe336c741846923562cdc63882750a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdfc1a790290d2626940bf4aa383f2316a54ac4330a3521ae2a78bcd003e10b44358514934b269428d49bb9b6a063c1bf902904e61a4c343832b0bd64bec4cf8c21078204a46318cb907ba401c3a98516934b0614288499fa5f60aac12e499786521a6c2a78d3c931726141a486930d0e34e24c2c753200e14624c1d23f232925de35e8c5a92e31d4c8e5815892cb0fe44d148518a5a21424a8c6cf0b0a23c678b84d7006523b649f852d129121ae06b843290373b8c12382c11f2917462de82728af31e644b842ab92420f020f4c5d10af1063e0c7837f03d20d3c34d90290d220aac36786871b6a0cac6468479103607a434d90290d220aac36786870d2620ae3088f6290370dfc0f4834f031e1a6c8148691009a0aac36786871cf224141968693060e46ec1e08d4d08fb325452541e984de063a0f1c09d08f2318a0c7c2ab06fe1a6c4c281e3031e0aac1bf81e9103639646f285af08fa4a7c2f5481b855608cc0f4837f178a17aa0b7c805103605bc7688e4510d63b6240dce691f5a21ac7dd48059e9605bc76243df880e0f7c3e7c6110c92162c4b586088e1f23c42bd45d39c2610dc70843eb8c263bca0f4c2ab1186063c15585850d9e1f3c0f185d310360f020f1c18f05560dfc189826d0b5e4a7c0f185eb25f2230c2a341e386060c4418988c306b209345ea9156831f0dfc1f58e5920520cac0c786f712c9063e8e683eb1cb236d481488eb06560aac1bf818f04e611f441581e903c61c3c99685ea8e1f095c4c180db0f82308223ec6f30bb620120c7c2ab239a0fac8148e591b6a23ac0c791cf0e1d063e155897707d64be41f58c43031e0c1c8e69029065646c472c8db511d60cb434886930556176c97789510c9223b41f7847d09c123b64768c4687d70aac1bf869b07d6261637b8cd69307191412b87a708fa036a4bbc8c30a8925c669d860a8e1f093432443eb845a089c11991cd05560dfc136870f1ede17ac1f581e903c636d463186450c910fae367837f07820f2c41586db07d61f9c304496f99a218124b5c2df051120fe499893b124a1a9469a477f8c0a181c04e814085570dfc155883f0efe4764482834e92cb0c4c2ec8804907f20fc155837f0efe49ac640477f92ca0aac2f28617055620fc4be877f24fd259641f82ab0bca152a41fc2ab06fe20fc137834f031a320241fc2ab0dee0dfc18985d9107e39644aed0290656201241fc2ab239a1bdc1bf8f65045a02b413185e5249e1514872831302c60eac32a865d107d254e06f80e51c9525463e08430927317bc71549199272385a274cf7f1efa10e470e44e397d630bc28f8c0a8557138c15590290d1a254c2748891120f241c53c44e99232138c274491986fe0aac6da91cd18c624644a8495389c629724a8c90712a10aae1d5833309c608cc48382aa92a30ccc27183ab0555250e017801f025924565e6834e89c7138c48a837f120e08cc6578bcd00b6186c65c43999c36385c7018e371c7e0e6249ccf5908723d72490c0c51241206e3e083591036131a490c0d503e120ae1bf888107821514415491586fe24541a7812909c6241c6da8c631233186c2018cb8922b08cc27189078d8200342f548c9865207e243ec4a516b51f3e1bf869b0f9d21366fb8d80904700e401b8e428ba321342e8470f8bb648ac379837f10464734387887d0d9a033425186850d021a0c63188c907dd078607281e0900b4bf41e1477d8efa0f0a387c6f306fe3d941ac870f04da06c41a78cf921a51c3e1ac86f306fe0f2c1e1818f209a1c3a3ffc98b135e2d5c359c6251b71157e0fe922f24ad14d667c83a9226e0f2a271c37f0abe14d437c84e30a3a25f468092f9152e1b3434386b322ca0d2422f8059025a00bc217826f0ffe300c76c8fb11c6213e40b789768fff16a44838e308b53189431a851f1851138e2718a370a6a138c2a586f90b5213fa3e7d08d0fca1aec8ba45a986fe17542d483290d76234c1ce825920e116a654b8ed50b5227ec09e8a468af71f3c7d244e38bb615ec48a84e3152e117c4268ed9125627ac09e8a288af715ec48a45a9925a249426586b1123224ca2bdc5db08be17842718a9706fe15ec15c85a9100a28fa2d4c5e10b521ffc4f945a98996178409e86b11daa33dc76c86cb0c4618942d48c6085730ae44c6892112b20e544b142b989960ae43ff86b11231201671e87f1100a29044dd92d5140524864c2894112b2258c2ba862310bd1ffe71e87f10ffa2f722d4c57107f23b3c2d483190c750ae615c8943133e1ffc4b249198ae20fe42d48323124d1ffe3ff92d4922b29142718a97127227e409e85db14fe117c6e88a70912f1aa48484535912e29844bc854706fe1bcc36692f70d0e1acc1a4845f0a6a21347dd489794fa25e42a3837f0de61b3497b86870d660d2422f85351f7617466018c108abf174448a8823112e24642ea838706fe291c5408a6b0996189435486eb0abe211248ccb3908be371444885ea922b29f4411c37f11021be48eb854325ee09ac8e745d194c20dfc37985d120764be409d868708be0d244118c531f7638c45168907887a10ec7d4914d1f6123262468ce2907f3eec7168f831e9639a416780e724c62f5a2e8c6f306fe174472c883f21191746379837f1192174452f89f1147a298c52c8c230996157c8f548c98de60dfc34d845f145a) (ReplayFast.packedGroup 6 0x29843bb85e10bb6117c1c78231025a40cc8ba86b512f23f2c5318a5d0c4a26621c7c3470d26263c1ac838f0aa5219e97380d303f248342198687068645ac06188668ea71d4c1a7834904620cb4113839914951d4e3a987ff809a09bc5e6475382fe1d4c118869b01a6153c2f0812d0a8e1ad43ff8e790bb640ca3a9c47d0a9e1d4c2a386b5068e2f34349801f0a3622f443e895c90cf0354381895d0ec91d4e97380d303f210cc1a180d501861d4a3ffc3a103421dda0c7c0d921a105fe0bf818f1bb51fd67a0842e88fb17942a7417f82fe08c40b78349025a0444086847c82df23ac963816e8fcb10b476e8ccf01b241ca306c60d230e180a381c0d501860c5a0bfc6cf01a607cc34d834f068e1a4c343869106560e845e685af009a4a7c381860d1ec61794289854f16fe05fc90687991d7e25547df877d9c6e10e47e1417f8bca2f34026817f10d625748d88f1a8b87035406182891e36345412e85c304e51c0e1a78bcd009a034c0f98703241a151c75f930d131d1c0e1a78bcd009a007c069834706561a443438693021e1c0c06280c3018e0a240ac85151a2a153c2ed86508ecb0c5c928457981aa035c18b85790a351c0e29a81590a2a153c38180d90ea70c5c6e4470381b6146c964857992ba10b229ac0d501ae0a2418b8d15232209ca237c6050f7a09ca210c431234e15e20b7c691099a23aa069c16f01a50e6693c8d8700650aae3158c5081a7490c069417b851225ba0b7c4b700b1034e02c84b700b2179c02c816f0bd2034c846817b152e0aac1c385dd0a4615241378dff08dd0aae0b7837f06920cb4069869304da0f0408d920282f701641bf80d3044e08b4119823102de42341a48db511d60cb40bd86870bd2147421086910d26085415587e70f82177427083990efe1b6c7038534855717a428e8215055617741ccca6121c20e62155c2ab0842177438142ab86060aaa381c28912de1b6c61083c50622406c39b851a8c9736ac4c045638d9e117c13680068417162c3bf820b0ca1133623c8c4688df266c4cc899d1f6a2652214c52f13390ea63ff89ac873329647f68a5c82df034c118812d1856292a069c37f069e034c02c80871799034e02c85e700b240a472c832b01a609cc2ee899e81a701642278059205217a4069837f069e3964181901b07523ff4348830706560a243a985630852192c12e83bb0a460c1c1bf834f099a40a419583030512016472c8435075623841cc816f12490e667208e3f073211bc5b8464b989a0162214c6870d2610a21d4c5dd00b1063e9868a4a81a70c1c1bf902906560c0c14480591cb2177413383a9152e063c00f85491d7e148c2a486930e062494470932b0f82034c32547038d2225bc36d83c50f82158e7fe8d14875340a41d4805888531454229851a87531a1c230844f22d5063e1bf891480b301640c7422b809e0234026834e80b31a34369805906fe40a41a4826b120a48920c7c059031e09bc72c418f831e476402c837f120a2f920c7c3a900b2063c1bf869b1b6a3f841198caf04561a1c3488905085206440c185171306168436d925a8853013473c43a980b209bc02c818f06fe1a6c1a79029009a1a1c34883a91ada39e21d4cdb5205201641bf834f009a23ac482818f04d209c42f58867078210a417283a9018645140c8808c860b07a463589b884bf39fc766405986fe0c1437c80590efa01641bf868d22c5016602c856300b2063c35e8329060a097c381836d06fe220434d82590fca230c62e470386fe2204464425f831e016435e83050df2097c1dd88d284bf0164182818f04be14e4861425f8d7a0ca472c837f03f2097c1b6405986fe0c144438703060a1be40c7837f1b6a1d9444083cb03ce25c402c83490d261a1c196851b031e344c11988c5085217aa02cc3050eca36d4381805906fe220437c83cb03ce25c40c78d130466089c63b85eb0d721fd23b2c26d0e070c140c78765060e1c0a3b2cdb520521a1c349837f069e1be41e587650ea61fd6478851a8e070c1438188c311220c140c7837f22f2336c1c390290632344c2f5800d0a26241c50889ef149a262c1bb879f0fea38f24c5cadf04ee1aac3598adc8e070c0c1bf834f20520c146da86870d261be40c783c50ea6079c1d9851a860b1c0c182498586522a8a182c18f060a1ad44c29329149526162ed8304909b0fe47cb4305860a4af4426497790862542426c18f060a0ca461b908d1cb221348ec900512ed21364268305031e0ca461b908d1cb20dfc34d830d044e261462e87e52586054412f90e90d7a0cd44c08c7720d24aa428a9007079526160c786bd06520dfc186869b186e0cd484686110dca4aa48748ccf03c6265a472d0e9028121361828e59031e0dfc4c38259004e4b0c3f2430591ca21341828985195e17aa4c2c9bb046617aa182cdb5060a063c1bf8429130a0d3c1a4832d118926160c78305109a23c634d895d00b20d0c11385b711e125762e08272909b21f4182c305031e0dfc8ec898506921a4c343898b02fd1d961bf895c860b36d418287651fc217aa3b2c18f0d0e1a4c0bf91cd06fe482463143058bb2063c1bf89a5044e08c43b283490d2223ac0c7822d258e08542ea86b91ece18844268c470609213693c85d508d211e40068c3b109a29423b2c6b90d360d0c63b8765024e05fa4d2c18f0d72)) (q (ReplayFast.packedGroup 6 0xe0c42d81270252050417188b720c202240c887ff073e00cc98185910bc243940d08886916f00d428280d30dc60e0c415885b0252049c17190e90282219e41f827290b707cc9068547261a263c9458ebe907f46cc3bb482b8a0a00d41a083830dae1b7437180d30d3620ac2f086b50a7a4b944a192e7107e163c34a8e7909aa2d7241fd28b128622f4973883f04562a5241fc6e321d21a3c63b817b00a603143ff482b81a608dc01a86e321d20e0c282882b253e101420180d3034220fc09380330afe0b8c2c883a110b6221c55a88670ea741843a948678dc6219a443c1fb1e66219c83082711ce60a847c54867841a2d6c139485b806a1414371838310564a7c20280d3107e049c8748403006615fc0c8820d2612215e23d8a4a85c71e14171483f8afe0e840f9854f16fe4b9c096817b265a042c8d98348905714142f542e38dc623943bf82e312dd141606985db0a0a0e84872854503423e723ffc6e32401141606980350bb61b8c1a083a107061b5c0d082370d721a6c2ea92e501a614143b2812912ee487c129877704e64184044849306b22f523bbc0fd062d1d965bf8f9c8a0b161435c854f0a0a064442d824d0ba11d4e1388f2281eb023407a8f2284170504105809b0efd193e8d98272884f333c3f283e9084e4c22106c0d9018e25bc18b820d04e519266c384db0aa5183670487ff1e0117fe7ba8f2f053239ba2bdc34f0af517e64708e53153515ee0ea876505c609ca266ce251dfe3b3490c8e628847193c04d83a1123622dc46b891f123a2ed467e441f8ade16b4676859688033e7c155cc5718a60aac62c43ef84664a7a1e3c58b073f4b1c266434f818a031c328420b88be05042ff85f90196082a116c58b0c19075616c831682332f1c965839516462de201ac035078e0e7c01a83c7045a0d3c08c81d50af5078e71987271cdd07562a18856823300d41a7882b006a0d3c1e3822d0ea6339434692bf245a318c34d8cad0c3e10042f580d3006a0f1c116869b0ea633943468cad257e0d3c30f922d18c610040d086490d2213340f18119015219143fa80d30742376c672868d257e107c0f28513069e08b49168c630d221a4c1f7818303a90fbe0b18423054a123c4ae83ee88470a4c1d0852b1ce61c9c71b441f83ca06140ea440188021a4434981e307de107c2119308878f0f1c25d8752878f00d43a980d3069e1f3c03a83c70bc21fd21e3c0350ea61f3c1a780d30eee20ac68986f10a86215c2f486cd042a1a741aa8a4d24f244246314355834220fc6c087f11fd63f7c3cd87fd102e49dc1e3911f06aa27f447a89ca907f29ec53b871d14dd20ae06980750fe91f3e1a781e31b420d1c63182270f9d1dde2ed80d3006a1ddc03a834f0feb295493c88a918c51dde1a781e30b0a0d1c11385a88ea700d41a7857b949649e46c38c62869f08c46a843478d9e0d3c1a381290d261a1c348857a846b00ac24082348b5f08c411381e30b52162c87488fc8b531844623896b0c0515ee34d81e31055159626d8c848a2342a47ce417f9356259c4d6894919fa26ba01ac035096e05fc2f4803482ff00d42f3817e86af148c7ce434991c245fc4f4417f81a61bec34d817f14c108de03a8a6084570354061876482ff224403a4035806a08ac041826f1229033e0f48f9e806b034c01a8019004e02fc06481ef025a0e3a01ac0d302fe0d5c01a822d046e215c28983a1034221447ce403586ae05fc01a83490d0e033c1efc6f10d99033e01a834f069208c4475868d06ae05fc34d8cad01a608cc1d083df1bfe2554067848792fa3e721efc32d02ba033e3a985ea806b0d5c06983a1128600d42f08233068e16bc2ef86930d0e175494f88670fea01d422f8511176a2ce44be8fca806b250c97380d306ae0e840bf9303006a344c37885db0bca215c366842f118a1a0c0678e5b0fae0a243288c2b1a2a0f7c980916512f628ac2d48fc1087a38e21efc95506e214b42bd40cf8de215aa01ac0d312860d5c1d0817f0d3600d472d83df0ad23514067897d112201d45da8f9c819f1a6c067403582fe12ec01a40cf9e82402c28c80cf1e2e22f201ac0d307420d5c4338ebf12aa250c243801b006a033c343856512fa31c449745659e1a3b7c1df8e36890f144c5e68215107d0d5e1ab8ce50d1a05fc2b292be87bf072c4b8435782fe159c0bf8357069e0d241138231065a00cc1ef8d1302ba3c8493c892e87bf0d5c1a4832d069e089c11880330d221a1c3468693046605fc34d854b0eee142c0ac848707be32b48e18f668eef0d2434386931e4224bc13f83e50a35121e28583ef090e010a1abc69b02fe0d5c3788d13241a034c1d088c90eee4a0c3728487125e49e42a88c2b110d232606981a091231b3c5cf48878d26033a29ac45f00ea2ed459c8f9e86af034c2a583a102fe0d5c29a8075176a4a0c49d453582fe1a6c367861100850d5e97380d3074246ac0fc843302162c9c34883430976035406180d70e0604b4144876504e6007c29a80751ab22ed41ab8a5090d74a0c49748578de24bda3ffc4391e0505fe06981f302fe02fc1159287071f35d4790885682ff0e3c0bf89608ea71a1c914438f82fe1d4c1c7834f069209bc34980d3126207cc75f91ab24050e3e3ff80d300ea0e3c2f28b7f07423e745a18a62871f034c1d0807503e61a6c4338ebf12aa) (q (ReplayFast.packedGroup 6 0x57408b8553109a2932041c089006a1b7404180d505560d2c34386cd0a86172401a80d30706017c04185e10112344c155834b0d26068434d86e30dba1b5c06a86870d220cac366854305720e84196815d04a50ae62428f62855702240418d1301aa17840699303128649e42a181a107423e7428f8a3a823717841c1811a851f104c0f1c5271f59035604480831a26178402f80d3006a0e0c36b86dd0d3603540f1834b0d261a1c3668d610a860a3c2b3906106960cb40ae81a107420ef4155933105722682155d33105550ef60d083a110990a3e0f1834b065a02240418d13006a1b7434386cd0a860574069838300be17840d080d507421a4c34d86d70656094e115825f206e154c49741e3811200d436e825301a600d402f80830bc2022468981a107421b7491581e30ace069c36686850aa60a341fc8a4c851b3ef4719843b1f7d078e04480350dba15ac069803507060e8402f80890106344c2f081a101aa1b5c34d854325ce250c906828f0b1e4a0c3658e7900a624cc1fc85ff03c5035604480831a26178402f80d3006a0e841c186dd0dc60a341a586870d220cac19681a10d9a05ec2a180c501aa056c0f7884d266224ca1d4c57b1d0a09ca146c0890106017c069803507061b74371834104a60a32173c39f00650a3617383a90c0e1ef48a8828c875315ec253858d26110b9e1d08d13034205bc12b868f0d061634366822b0ace150c09a875b0aa621aa155c94712ca17fa12bc6050f7a219a0b7c5fd02de15ea041c05f01a60e840418535029305242bf805f006a1b8c2428c89049f129c984416f9bfa334412782128293017c2f5411b878e4c0a041c05f01a600d41d086e3010601d422f8b39176a3f042f585a10d2216041a5811b117a3f1a08dc439086e38e49608fca8107017c1f785ea80bf176c02f85d50a25017e069808300ea176c02f82330462052408d8406829300d41c1805f04621b8c953805f04de017c11380d3006a0e0c04485db01060aac118817f09b60e8425191ad067e0d1436b869b02de49e425e88c504ae09b42da82e70292239a0bfc07514a905be01a80d30742022404185db00ea2ed402f8383235a0cfc1188227068a0aac36b869b0752136c0bf8799097a05ba0bfc6b919b6171c12f851b08e205fa1d4c4a32056120c25e802f09ae05ba155c07501960334211405f81a6176c04180750baa017c24282ab2606046e93c8a5480bf176c069808300ea017c08d82ab86961a4c2a88a548237017c01a86e30112176c069808300ea2ed41c183a102364184249411b86821b8c2ed83830dae1a6c08d8129254d046e08d80530925046e973828f025a042c08882df0b6a05fa02fc5db01a6020c03a809d00be0ea41a5811b010a0aaa08dc05f01a600d41c185db010601d483083a9069603dc25186930d361b5c3438d61065a0e84046801f0906046c2a5897d02ba09c413485f882370cb403a8bb50742336c2e383bd0236470c998817e875300d402f80890dba094e48292c10ad5017e04e85db01a6020c03a82530696122402f82ab91d611dc52a4253813a00d406980890bb6020c03a838306820aac09381290b0e295493c803304a6084c8da82728557128c03a8bb50742250c24184bd0752483415543a98d72336c26a8b270af204d2155c2ab05bf14442b3928285570ea44d540838112176c069803507420e0c371869b108616142ea851301060d141138231067e1bb44a8879903420e7c23a88c5080e12f40b782570556034c0d082de84af095c13080db0293052486242ab810609bc0698035074202242ed85d50a26020c34d833f044e1b8c421823112a20e0c3768799034216141a2839f080e12f40b788c508ea1b5c0ea82ab0d0a045c58b8195218a191c48942ab8dc61bb423d85850dae16d468a827514aa28644f792891409075621e84371c6905be2a5897d10ae013c3be40838baa034c01a85db0b0a1b8c42183830dae1a6c155834b0d260c64343832b065a3d8c0b78083010a121420040838b0a020c0ea87bd0b7a181216fc3a11f2d07560d0858507420754245805104e61c0c8d98fff02b213320eac513034211ec2f685a3074210047a8807320c2221c14482df0959020e1f8840100e6418404182690a26068423d83a1095a075424344ad8b0a34542e682750812214422187c90f3a238a0eac6210c8e07542568ff50a3a14141fc8a6a8a0b414479189ca890f152c24342ab8baa034c01a80890bb6144c2c286e310860e841c181a1073e4c0c1558127025200cc90f82530eee09cc8308577120a064470084932032239c7ce8ea90aba1e647cc84371e5e39bc7a88b891f0d0aae2c2928b0556095c3de87770a090aae945864f0555221e2ff88111ee9215e2a5897d1f7d1bb62c286ed1a6e1822155c777251609ca044c0d307420224119823110ae221c2ed845f0342296445b8a4b055649e42038fc0916f0fe451640cf88be033a443c85701a608da42dc5c70aa5215e01a8089067e08c411983830dae1a6c213882b866a101c341839e884f375c210ce0114950b8e3f284270b161082044c0891056034c171482b81a601d43ffc5db14c1022601a83830dc602241a5869b0d0e1a4c34886d710ae3d8a282c5d10c091006244805e8113034c282808905c706841d0845f080102264158505006a1b8c87480d30742) (ReplayFast.packedGroup 6 0x2fdc0ea851d04ae089c12e8345024e08d404c809b013a032c0668dab0bf62e743bf423597ee08d468b425d844e2fdc82686e3045a02246d5822709b644bc462422d829608b40cc868304c205ec1b382e505ba181212bc03501a62fdc194869b193e06c409386e3011236ac11b86851909094e04584c322a508de26e825122ce084a116c14b202a09840cc422b86da086e2bb827283ab00d419480d303aa1aec12c9089001a0da40e9858511d2463c63e86451a290836194930d08f60d2c1138fc50b51075606981d503eb281450c89bd14a6295c1c6869f21fd07560ea86a10d3e29d20eac0d30d8607541158a75143e20b47ef821b105a3f7c41a8717041a07d2115c1d501a61b0c41a87170456288c95a8a2084571b0c4168fdf043620b47ef88350e2e4ad453d916f03e90756069803503aa1b0c115882f1fd60ca4986847b0696085411385970ada16a2115c82d1fbe29a450e8a6d1412083690d916f071a29bc043905083eb26d44ff8a13141618ac88541d5806a0ca4069869b03aa1aec12c90992112003482e81d30d9e161434a88e9231e0e9432280d90bba2c5a0eac0d30d9220e43db81d501eb28644de8a5301ea295a0eac0d30d9207d453481d5143907d6069803502de213c364882d1fbe07d41068a23043729fc53b8a0f043629c2106c6c9105e3fac1158a27144208344db422b8d9220d438b882f1fd608ac11689c52436272a116d0ff22160e344638a7a845728344da8a13041b15c41938d8083eb034c0fa8a2314fe283c1c680ce83eb20d438b81d5144e432c50f41d5905a3f7c30c89b5139645bc4e1416f81a6264c96182552046336a0aec68f237905361138bf70ac9052699e8fd9026b09d40cf92f281eb0bbc89a8a0481ab40bc88540cf8746021e3108fc880bf4c3452a4035806a179c02f403580be12ec01a85e500bd00d6069823701a600d41c1805f019e177c0d08513010e0e8436b86e30d36176406a80f5044e08c419f882b237e375c2498479006609bc0ea8545029a13648c2811d1d02244207ac0d30d360d2c34986870d220cac196839f014e3d8c0198475010a170c18082730f0a190c12e40cf80be177c0698237006a021c067838320c204a41a086d70d3620ac21040cf80be177c06980350706017c1a280870252049c1a086d70dc61a6c11b882b237e033a06acccf0fca00c411640cf82821974334846e810f017c2f3805f0bca034c02f84bb074211f40d0876481070144046405f80be17a404184b700bd020e06983a1010614d402f80d30742021c06a80cf011607cc137834b01ea0cb413482710a4605741a440f580be0d2c343845522d5033e06a808701a6017c1d081a1019e0d5c655819925b207d474080fb0e6d033e0418087019e08c411380d500be00d41c186e301a603d4655819925b23a040a6814102f503d606980d503e603d475f893081eb46ac94d40d588c2017a067c03507061b8c06982aa810f034c02f83a1010e068406780d501160d5a06ac083019e1afc0438035068a0d041c186d70dc6034c34d80d503e64b9c906828d04563afc4c7868f026a154a067c05f08ca034c01a83830dc6020c0438345019e0074094828d04561a3c34184330a29033e0438035068a0d0404186e30706034c07a8127019e16340b740f5a5ce04b4146810b02221a0c28a4087806a0d141a0808301a6017c37183830dae1a6c04385490d7e022c06ac1270252033c018858d041a1a54984847b09bd033e105828c810f14ec97380d5025a021c146822b0d1e10cc06740d58a764b9c085811108c6033e146845310c102262c6820a8107177402fc0d3006a0e8402f808306e2022406a80f5019d046e2a1863681eb046c2f083830dae1a6c07a834b046220aa07ac3830dae1b8c34d86930d0e1a4415c40d58112034c01a808306e2017c1c1814900ea302c0f48c0515762d345c8857510bd0226069803501060dc402f808907420e0c36e86e301aa03d41a282270462094c366868304ae117c0f48fc11d5613b47e5425782f603140568e011455094e689854304de24ac1b883a104be46ac0ae81170aa628aa07ac08301a60dc402f83a1019e020c01a838301aa034c1b8805f074203d44dc87530dba1b3434186870dc60a340b7c20d261205bc12b40f58112035468980d3006a020c1b8805f07420e0c371854304a6484407a834b0d220cac0bd87d7266224aa07ad0611372013407a4253811203542a1808300be00d41c186e301a6094c155c34b0d220cac146c17b23660ea2129d30d1455035606980830a2608cc94f8075146d020e02f808901a600d41c186d70d36020c10a823304620cfc06a85eb1a26094c19a84070d3a49e41aa8a4c84a7034c02f8083046602242f58d1303420e84129826f24560752129c05f010608cc04485eb0a86094c069803500be020c11980d50bd602242a183831a26068419f8231044e0d141d0869b1bae159c1c7828d05be24bc36584db09ba41a42a8428d8dc646ac0ae81170aa600bc82240d5806a020c19f82310466089c02f80d307420e0c36b86e30d360b8c41581a101aa09bc0eac28d03aa1df206ac08300be08cc04485eb0a860354129c0f7009d035606980350742020c1c1805f0d361b5c1198231067e20ac04485eb1a2606842a180d505be08c46eb8e01125d03560d083a12356)))) (q (q (ReplayFast.packedGroup 6 0xda48c7833501aa02b417240a78112003401a92bd0d6e0ca468485e50bc21a6c8eb86f10bd2340428e922b08be029c08f815d02364b9c0fc86d10436099c13482450992014c182814d07f213c43ed87f71c7a0b8a0a6c45f1bd6299c4638a68814f003435b91d70652178434d904d193e1b5c13182ab0459022600685e9011200d495e83c7001a1adc2f2861101aa04a45fb80a7024e0d1447280f503e904a635b854703f23404131823481ab003435b85e5209a327c36e8d0121d204a42a34089806a4af4069800d0d6e1794194869b23ae1bc4448820d029a0d1497381f901aa099c50c808900d60d8c82a8a5314ae26f450282ef071a362a044c36b070e02220a6c035257a00348eb85e50bc2083434d86b701a60ca43678c9f042a098c7f883690ada0e1c52685970fe23fac7ef881724ee294c7ed89bc8253098c80a88c4814f16bc1a34089937a4444529405f880e46fa006c05f001a12ec530405f806a0ca4006869b00be0224053822704660a3452a40a7811200d435e81f504aa003419480d3015e2952044c00d0112029c118834514aa1fd459540a7801a029c5d185ea814f00d4044800d00be4af419480d30bc60b7493c80a7024e04a40a688a90065053612885830572084c139907d046d029e4be854b09fd022602f80d3006a4af40068c9f042a08cc16f4071806a1af430886cf06521a6c64f8071044e08c4325868f04161fb40a9907880bf18440698035257a00340a680a700be049c09480891b5603d41cf88c504ba17ac1298a60814f053430886cf006a0ca495e800d01a61a6c11983ef0afe49cc0538685190a29520a6c035257a327c11382dd041a11ec2d4868f237a05320a9c153248e0daa115c335045600cc75392a6845700c411542e59d4e124a0a0c6e3130200cc0a0906907c64a9a16fca11144a29ac53e89c90f0229e216ec00d14a908b635b82632341086e368855120d21a52057c4d5015e2c9c6584071806a35a464f8231044e1af419480d30d36086c038825502aa08b465842878826107a11bc57706cd08d636e81b083f300d419481f506da0d140fc415d8d6e1784194869b25ce250c26f858f0d2a1b5c0d886b7130903d6128825502f5003600692bd0069003600685d5001a08cc0698035061a0ca464f86e302ba03d42d0868f0d06160411581f504aa02bc42d836a81eb003411985e302ba00d418686d70652327c069869b01ea049c14385df00b608d411b868f237a245a143c1272586095e1288256846f016c11a92170d0a361c11b4235909e2f8c361882d1fbe294c52b8a05143245bc90d8c3e81eb00342ef800d0b3a034c360800d046600d464f805b065204b40888fab0bc60c3436b869b0d2a467434e897d0d8620e43db855301e908ae82280531bad05760068233006a327c18686d70dba1b8c19480d30d3649cc1f7857f0bbe016c053868502ba049c0a0825104260a1c115818303220d9c63e80af2496292a115c25110cd057697384850b51029e02d91750282094441f822a801b00342ec800d09760b740068617014e00d416f85e708fa057435e83290d3608d48268c9f05ca1b5c1188eb507c24a9a11ac94325ce18dc14682350e8e4112172c69b209a327c36b8c5d1189057600c815c85bf1a6c01a8329014e0b749618251051a292a16ec00d0d820b7425d85e721c90b7600684bb014e0b7451682df105e3fac52e8e3d14b10b8e1fc865f14dd0b7e361905b0d46307216ec5e700190aae8198ff084af1af419480d30d362fdc4c9815111d2260463b803307d2146a116c8e909b602ba053c0a7006a00342f3869b04620ca4367882b0976109a10dc231044e1b3c19480d30d361af4325836d06d2162c0aa88e91189029e0538035193e003498681d483eb0ca41b690a503e9029e01a8c9f06520034069869b17ee049c05381d58976292a0aec02b24fa46fa0a0c14105cd03563de87e72362086c1b340a7814e050411b86850aa2120423f803304a2084c14380af06ce15dc0a7830104e502be8118552814f0574053400d83aa00d419480d30d36035435d8259211200341b481d30d9e161434a80af1fe2143c2e68647074902be069800d0d9e096435d869b0b0a464c1948369070e42240e9905d11d207d446285dd015e218c0b785cd0d3e18846dc41f586520da40698c9f227208aa0a5c71d23b6103a06ac22d01a600d40ea814b01aa0ca434d8257044e07d4146d2790b1e392212bc0d3006a07540a580d5045a1474194869b193e06c497389430dba163c7248a4b05f615ac0ab8da68297052c52586c1051905be290852b17d9052e01a80d304ae052c04e88e90aa2098c5ec414b845a095c113803502de213c5fb81d509b6052c93c88c482970854069851d0652049c0a586ff1be2066472b841517d6218c1308367070e447c1fb4257806a05bc1168bf701a61b040ea8329193e049c12b82ab051a23ca12bc25104ae0ae638191b522724a8410942aba4f200ca116c6c1045a292c146c4b70bd508d60889094845b00d4116820c81ab1b0481c890912e62afc4c489a722de18ac06a422d845a0a341a282350f9e292a116c28d044e00d45fb81d50a3a4134371822d011236ac1cf88c4851b08d401a8bf70d82034c64f81b1024e1b8c044825d02f6094452582530bd5097612a91b304af31b41394235806a) (ReplayFast.packedGroup 6 0x802116c6bd068905862bf823902c106ae35d8259202a06ac36885530cfa3f945ec822d073611cc24a42df8d461494361882d0fbe20d440184131f6a18ac28182df0b650b8e19882e28693186c0428033080609bc2d043478c3615fc09c432ba09220bc403879d0c4a17d2114c3c7006608a4202929e85f715fc7c942df870e0b7a110c507044105ee35b8d130342176c34b82fb0df218440bd889085f7344c16e86b7034217a400684af065612f400d80db047a0bea1a2c33123710d0623a84a720e50cfe2a3904a844b0cbc112432da2ee437a17dc08d05f50cae0ad84bd0656036a0bdc303076e099c950817a86570e6c8454287843a0a1a194c68f0d263fc2186c4cb061a197a188cbd906210c9e773865e86230d9c0898552861b0c343fc40f988f60d6407c430d8fba13c2182c7990ebe124a112c225170d0c0612c908885f7095413942e788f638042d4801d1bad0b9619792d685c713643a642df847e32fa037c6cf00dd0b760f391e4858f468c73e83688573096435d83c1214245cc949405f9d860bd200cc0190056017a146c14f218909ee0a78197039a0d9a100c3a52101068e04d8af8834300b41978251234105768a788be82930384316413f8dee0b9a025c00d057205740d1820100961a9436288390f6e20b43ca8fdf105e1e7466282151d220c6c14980750c2217b40d0827b051a05248358061027d0a365098a0f10fe0a3213dc6a50d8a20b47ef8a2713fe09ec93b42018346057414982b9040220bc163420184020b1e88789fc840320e43db879d0f1a080402580750bda06844fc89e713fa21ec1d883af1d660e8c57d911901d20bb40dd86310432378a100c04b13d1068e0ae829300960ae403a85ed1b1e1b14417882d10721e747ef87950f6e068c16e89cf1fb24cf41c491dd06463bf41d883af00ce080416380e91bc627944f0863120010b7603a8b0515e6230458182df033e4bc20d1c04b00ea2b8c5788ae1071a0e8c3108fc915d1057602582b900ea0574362882d10723f7c3ca87b7034648ec54689b305ba272c43789c7051b19ac14642dd95662a7c557827b8b0a0b7a0d1c2b90096057436288390f6e20bc03a81a304f62c0c02581a113c243fc4d8427b8f3a27440a48afd150a3ba457f41a395c62bc45778ae1243a2a0a09fca0514763f6499e91dd027e09ec08181a2857312ec525804b097601d423d864121c21b144168fdf105e1e7415c8075179e27c40a48a128573012c03a82b913e2021c80042b98096286a0aec69f0d4a0ae46c7404b801a057417183fd13e20b8c17282dd009646ec79c8e9085bb012c4fe415d85ca0b8c0ae8a5d13ee1a9416e8e8c85cf0e04173415d8702187c0258a571b0e423c10a830707d60acc055815c85cb012c171923b13950b8e02589e4857348ec54e404b801a0b8c0258381221e20d430f82b91eb620bc7f58a5f0b2212e471e8bd085c70ae40258381221e20d430f8f5b105e1e3425d91bb05c90ae600682b914ba0ae44ef804b221e20bc3c689f7207e0b768dd912080970ae4025800d221e20b47ef869f05ba0b8c1ca82fb138a1bbc4e3404b8976012a17dd10f105e1e7486389df255e273215cc2b900970eac02542e7975219f464242b985721be41c08fe9190a230c8dd89ef13ae369449742e593c227e4634903e857312ec46182b90b0a0b7416f82e3936a431c4e742dfa21e20bc3ce8d932466188413a8d148573230c16e859105be331491d90fb057238144da42df93ba273c70289e085bb26cc86389cc857312ec4e342ab84ea188492042a184ea3fca146ccc5063645846539143072235048168631038a42c492442858ade432212ec311060636d406d41f98b1207e212bc4ab07d9094e367910101ae0e8412c918b0e7622ca127c1c5174109163678f6281671014059423784c64cba11ac5671b7508ce70684391e4d08c637c85391af508b606391c5162d08ae3419015122d089e35186a111ed005e00b8a748437132c8f042138d7a4ca2106c62b14f5082e8ba8eda83f30cbc98c41f582a214e48054007860e001a0d8ced71f6a29ba0b0d2ab02bb0a142b24153825e421a0a6c11906e2104c2844141833a06640e58160827311ec1278f9282533cac73482a11f05049e22e8544823707f415040d58dea48da069c52b0a5e25fa057c6f9246d029e18790ed04f502262c2886c80e31b6c2d0401587aa00547c74035899628ea006c00d0bb601c401a82dd1ad2003419480d30d7209641b4908902ae44044c381f480e300342ed800d01a61a6c01a83290d760964844836903a6440416e807117ee40540fa88e9044e136c09c407185ba034c00680350d760ca412c83692112074c880869b1fe2044c3478552801b0224006803500e2029c29e92c3024e1b4c12b40a7801a01c401a832901121ad40fc825501a6344c0578a4a80e300d419492bd001a02242f28d130bc21a6c038904d193e1b5c11382310bd2317487481408113022401a80a701aa046c093800d0d6e17a45fb92bd065217942f0869b02520944131839903621b8c36b90e9045504a600686b70bd22fdc2f28329257a1784069869b03ea0db41b48227068a061447485631a2e18ec6808ea72551046e01a80d5014e00342f4812881ab029c00680350d6e0ca495e85e101a61a6c8268c9f0dc61b5c11885e904c6)) (q (ReplayFast.packedGroup 6 0x1dc24581ad0575094e3468681000e44041d0825322350dbe1b78e310e4e39b21b7d1df0e4e39942d58e548567346c8f482150f3a0acc3d8904e86831a642d086d50d290cbe738804b16310b765da804b151d0ade35786a716e900160028f78814700dc06f80a2848b0f44051d2dd2256028a114c435245507b62f6846c838315fc00585df0baa04e452540c98eea106c7d485ab1e8900a608181c0801700a400586f924e6032411484bb03d908a61c082b683db002c1cd8611019a027404d8b9d20e503260068313060e0edc44988a110f221c4457821d218e37b445485db113500a616e800b8df207b45c5800b005221d478986e306260c0c0648341029e2e145ea90728193026c04e860904ce4a82014c00d0d9e00840148027013a03240ad8f690b51002e0f686bd1b4209141c781e700160d9c840851b04aa12a406d400b82aa0e3c0f386f91716002c6d08245001a04bc68981ed072e09541b78bd9065e159c6fd83e5096e08a445e8647073a0e6458c8ec922b90e76097919b1e723a821ccc12f01a624fc4a68ec9247639c21cbc4750e6d0e3e37c8b8b1b4212ec12281ed078a0f0437183030682055c5ea434186ce3da485080f4801705440f585390016066a122c6bd1a261be45c581ed09760d04349867f0d220cbc12286e30c1e30841e283032362079c30584b30c8a17aa1a0c6f917161af40f68cb106d2055c12a80db04ce30841a043719e5a3e1414d8e6c86cb0e1c5d3436384ee39dc80f4357871a0c742b78ec7108a3fac39f84e50b290d5692f870a86972b9410e8a90867f1b1488786a1180d0cc68898b00865b16ac24f8f04865301a404a849721d50c460e9806a840f081c006823c8273184409c42f58df231e2153c4cb054d0ae676987fa84a3038c5cc4011a17a428c27e849d002209e2002c8210009092e7878f110872382a0fbc1f71ed908ce35b83de836b128424f8fae80bf0b0402f417d92fe26a4209898c81db08cc7924035894e1942010c0210bc605f40108699065217840da85df0baa213c2a5897d1e961b0c097882d01da255c79c8c6906923ed47dd83871a760d9c7d681130b4e154c01a89d723c228120dac0210bc2152c4be812f16323a820bec12f0042178c01085e10a9625f4750802104c6186c133869902fa391c94a87bd231905f612c85df04c6099c12a825102fa3a2405583490496136c7dd8c8508bd05f694a918d05160d1c525405fa45e23fa010c05f096e0082076cea1121240e47eb894e804304bc02f80ed0bba09c402f85e90a92148c75080ed00e606d401085e90a460e1c2f48b191e7241442f38348804336ec19483c106ce4a840eb81370226072c2a98021186a1a74361898f106e1d3c0be41b584d203b602f85e9086a03b418382b9025e148c2a48e2d07563a8401c82f507763c1c84381b50fe50bd67a5835106ce3e740898ef90e9222d47b88f072362072c40f42b984ce03b602f85e9086a0ae418885230a9204bc7168f8307360eac17a8ea106ca00e40d091f119c203b2194c68506510c4615c805f0bd235242918549025e0bd67c18ed505ea07147dc42b980be17a415c85230a923e747c18ed5038604bc17aced51c5a0d446ff8ea10c7e04046b142b9878217a40898ddd0396056c08b85530a461524750824b931e048c589417b8766173202fc05f0df205ec15c856a82f70bd418886bb034209642d1817b0a9625f4125431180be05ec25d85ea85eb017c37c82b90ad6017c0f382f50d760964850917302b50bd602f81e703da0bd4046801b02b609a41b342f580be079c0bd82f5062617aa17ac6f9171607b417a836704e6056c016801b04790bd612a80db096a17aa15cc17b0a950a267a3849d1e9906d60db81b51daa044c77c424b9e960e6c1d5835107763e0c160824b197a1e1c07680eb24d62342076cf4b1f060b04716827301ce0bd41498d3719de398202fc17b21ca15341d5835101da03ac73482b907360e748c48f0701c20c442d186bb04b206847a5828905260c1c7c182c100bd0a261d5835105123dc447d8cbd0f0e48549904311897e17aa17ec2c10b490ae6872854d01d639a415c85eb0caa0c4c7c183c101c6402417e80651da903b60bd90e50a9a38b403180ed0bd619541898f8301ce0bf41cd839d097d0bf67c183ab06a23e741e082c31242406c17e84311f721e0c3c48fad038e1e946aa849d22b23ecc6af8fbb1ee2180432940ed9b760d4435d825903420ae41cd839d01da3dc43f3906f05220c1c3098021011234ac40e40ed85720e7412c8f4b1c5a0eac1a8830f197a42ac3c3871f01da3c1c03c902081db35bc0f880ed1f06485473442b984b23d2c35d81a10b460eac1a88f9d21420ae48c08113060e46c43b78ef9072e3dc216ec39d0736239a0bdc17b073a0e6c473833e82f70cfc0bd827104d20b74196417b82f60cfc2f285db08be412c1a58311065a035c2188331025e17942ed8355069237ac5154331825e0fc41988e711d9229b2198c12f0bca176c1aa8c6906623ce21aacec914ad0d2e1338567078105ee2f2833f256e05ea1a4cc691e7218ac4ab434598d20cc65ca895685c71a6420184050b3a236c01989811a4e0b8a116c22f0bc618741838e8901560cc45a2822d04e60b9448b8348866331bc128825505221a64367857f1d7608e47f342018b8a) (q (ReplayFast.packedGroup 6 0xbec31083a2819f01b44f886b11496132433884d109a632542ab8a5d08d217c4404880d206a1e5c3db87a300da27c418d83811436281c1c49077267a40fc60b835f0762087c10c870923ed02a606c806d0096481a036ca6314961b4403680a90cc6298406789bf001a276486380d98bbe2962067ca4b0da201b4054866314c2298c06c813f251a033a06cc0d914b229742b88a4b0da201b4054866314c2185c745821501f203b4055901281f3036452c8a4b0da201b4054866314c2443c41a8803105e201c2b880f914b64b4c31a8aa9047e3bd42f940f98ae21b4412d81f904ea2cdc2f984690c42154425c84b10cfa13543d640ed949602a444686d100da198c530910f105e201c26d8aa914b6176405440d9949602a4446816114ba03642e78a5a81b3292c368806d0152198c5308a630c2a1bdc31a80d8815302a452d8a5f01fe298435086c5106a1c5c8658a62815300344ec806d14be03fc53085d514b248ec4df861f015203b452e88d514c502a62ea8a4b001a276412c80ff14c201b452c923b211e26fc10a861f060e0aec05481a304e61774055808d040641748ff80f9035503b630f80ec81ff178452c8a5f00da292c368800d13b2176c07f8a1b10b22f1450389bf1c46297207fca5b14c61a9c1ab8a0680db01b4059c00d13b101b60598a5b00da26fc0308a3d0d5a281c18e86dd005a296407f85e914c21c4c27782f881ff01b44df86dd005a2964503831d0166296c2b78061147a1ab43328a2c80db0ccc03683ab05260e1205dc5df14bd01b60598a5b14360e0403689bf140e298c07f8a61218e443c52c882f0382177c40380ba81ff02cc50d838100da281c18e89bf14b617847c08a588177297c96a8a5c816702ec50d838100da298c05989bf218e1ffa05dc0bb137e281c37180610756176c53085d90bba297c87280ed14ba486c53140ed949611ec3d3862114c6036694683a2817700342ed89d914c248ec059c5d514b101b61bf89d88003396c3eb80010e6e0472016c0b30c3a00b403080770d321b92016c5d50bc600b42c0842f0b3a160c2bf86830d22178411785df001a01dc30e82930d32164405d851d0a8a152c13e8163237646fc03a83510d920b1c41a845f0f9603640f4812704ce09a412a823709d203b4055856711ce245c30681b3051a053c07f80e91cd6046c0da806c823700ec1fd844480db099c13484e9058a08dc244822f01da046c84e806d10a5049e341869106d208ac1b680ab03a621ca08dc22f052616441338269046e387470c80ed057e122449c88de81b33ea47b98f2d1f6207fc02483cf04461d8c3b390ab0f760c3c1ff8f4f04d237aa05dc5d50bc600b42bf85df0176213c22f86c5106a1c5c7dd865702dd02ee2ea85e3005a1604217859d0afe177c0f480bb04e21c3a05dc02d0afe160c3418691045e02ec1588e89058e01d205dc22f03461754016857f0bc6177c0f48581085e167434186910d1e02ac48b870f01d609a480a807507022e2c674888118de2b1c4829009023900b611792b3091e00b200ac069012a0052059c6990c3a01dc37285e10f5d025e2098fac805b17541178097056200b405d86990c3a01dc95986e5070217842ef8591024e1e141d0807508be2ed459c8f351f1a39d408d8f54805b03641178097056209d405d92b30baa178c34c861d00ee1b9403081a30bc2177c016851d0a9612f40948269031606441b38901070e347c58a85530f5e3ae405981b114ad04a60a98272805b03641178097056202ec34c861d00ee4acc37280610346100c11c85e10bc6177c006812912fa12f40ce928f005a06b413982db235106b60c6856a833b068c0ce826904f6222c06d83670502400a0cec273051a47ea094c22f05624acc2ea861d0b2204a479581fd1e96054e73e8127890a4c2206cc0bb045e4acc2f186990c3a01dc04b86e500c217842ef800d052616448728127025239a479581fd1e9609a4716872702c63db40a940bb8d32187403b822f2566025c3728061034617842f1859101b202ec158819d052207ec06b80d9035a239c09341ad835a439409441ad81ae0364473419d88ea129c64440bb845e123c9594097845e4acc2f080770c3a1a6417f8097019a035c473838f0d32187403b877905fe025c06680d711ce02ec12982710bc2178c0068293033a0184872839d1cd238b40b18726833b1a6430e80770dc9025e05d81ad04a632241848267045e4acc13882ff060e0ba4201800d0bc2178c2ea861d052610b41518eb1114a009c04b8edb20b20d04454809700ea089c1b386c51ca220e40b1819d0f6e0dbc0eb83b511b90d0604b854b02c60dbc44d42a38baa178c11792b3080610b418485df098e01dc34c827d055a018405d81ad04a632241338271060e17842f185d5001a0a8c925897d07390a8e149854b02c60dbc53990bf00e902ee0d6825319120c24133822f256609c418384030bc2178c2ef85d500ee0a4c34c82a3085a0d040e680bb00ea29cc263856b04fa123c030854b02c60dba1c7c561024d02ee0e681d303a20e1c133827105d2003448089750aae131c2b5851d091e0dbc53980bb17910d0617f830707490a8e18380d705fe0e92129c2ff0bbe175403b861d0d320a8c66841ad845e121495940778c3a1a2c36786810d121a3436b85d50bbe08bc22f834104a6) (ReplayFast.packedGroup 6 0x36618d9133207d013e3f190f4804b383c011848f1caa12147a4804f092e0f5406f802501b210745eb81b70e3e104485e87b9104a0514236810702121abc2ba86390fd1036670780df006e008c39440c589ee3d3204cc1830b91014e21d804fa4ba484a011c0231df6014c04c8e0f100a3d2c0ba8e93009e00cc0b181cb01b207ba027c4b700463bec04c8e0f00a620140e5804e80a7014c72a80991c1e008c77d81630066159c0f881cb1e9a3b140768435089a115c7a382891e8a13f406240ed80463bec01981630ace07c40f980991c1e072c76281671d26036602c812e819f0034010815e8133008c77d816300660264064c4630ace07c423e83588133119404c8f4b00463bec0b1803325160234749801b001a05a41928ec50a62072c0ad8d13163102660b180991d261194945409980463bec7a5816920123b12029c0231df6058c01980991c1e03240f885671e9620140ba8e93096e014a064c0991c1e018c2478f4500463bec0b181b3039207340e58eef1e9a3d0c762809102ce3a4c0d28f3f0912039c1618f4907a212645bd92dc8133008c77d816301d6118c00684b71e9604bc8048e9302d23b12029c0530cce0164813404f8066058c0f8402380463b140b181651d260324707804d006605b406c8f4a8047013c04c80c91c1e058c019846504de4a2c07582711e2a3a4c72a8f3f02e6023c07083ad0e863d2c7a1872b1b961ccc7a38f4d05123d3c03481bb0045013e0648e0f02c600cc0678e9302e6013c7a540dd8066013e027801b01b3119c046404f88ce3d34749803307ae3d140238eef1aca359c02780eb1e2a395407082451e9209c479f83ad0e863d0c39581d302b2056c77882211e8e0a2412b806912160b147a740cf8192383c0b1810b001a04c2064c1711d26058c063c00d025d03161e78205082d030e33b8eee8143016c03ec00d026501ae0c58ec4806703c407b8e551c1e00cc5eb80c91e9e03dc07d8efb01e2395407e8f3f01ba031c062871f0e421cb43dc871100d610d407f92551d263d3403e865d0b761d04667864d079a3d242f6849908d901f67078063006e379c144805b04a23cec07c859f040e0a4c050406b8e421c4401980c91e9e03dc70780f11caa03f479f806b1a1e1d0c14982971e2a2fcc79d406b9e9201ac03e8f4680d701ac7a5871f214647e405fc4f51e9901f60648f4f0cba16ec1a7406b80d63d2403e8f4c80d703c472a80fb1df603247a792551d2601ac226875680fb03ec77d80ff01ba03dc70780330e4a1d8438f8063253a077407e8f3f006603dc70780f11caa0bac393406b9e8e00cc06182890e3e428c03e84f31e9a0044762818500d501f63ba91f901da3d12019c0f71c1e018c0788e55006e023c07d8efb01fa3cfc06180bf1aca359c0b1817725fe05c40678f4b1d2601ac08584f30a163d1c1448f4d0376036403e871f0e5a428c16682510eea105c7a18f3b1e8a0f34110821100b600ca06cc0f71c1e03ec77d81771e964bfc061816302e23a4c035850b021622e46f340c99e9a046c7a580d901fa3cfc162862101ee383c03180f11caa00dc04780fb1df6037406184a1037637d4873872d08c203246f3909d01ee03ec06380c302c64bfc285870c8193383c77d921302c64bfc0b88e9300d613cc28580c91e8d046e06c8f4501fa3cfc16280f71c1e018c0788e55006e023c07d8efb01ba10f487a871f1e9a12840dd87ee81f31d0c78a40d981fa3cfc16280f71c1e018c0788e55006e023c07d8efb01ba03647a3849f01f23d2c21d90f50e3e03fc3f740f981b23d1c24f80fd1e7e0b1407b8e0f00c603c472a8037011e03ec77d80dd018603e408d8df50e5a427403c816325fe01ac749411b81f603fc77d40f981f63bec07c80ff83763d3207cc0d91e8e127c07e8f3f058a03dc707806301e2395401b808f01f63bec06e80c3017e35946b38df522961cb4388909d00f2058c97f80cf0e863a4c283850d02aa3c5410487c506862f8206cc0fd1e7e0b1407b8e0f01e2395401b808f01f63bec06e844701b2142c7a692ff094206ec84e40ed890a3d2206cc0f71c1e03ec77d8f4b02ee03f479f82c500c603c472a808f01ba3d3425081bb2135033e77d8e0f25fe05c42198e92810f021c06c40bb84ee18941bb87a10f4619b442586ee800f176c2f28ba708be001a059c31d071a1a9c31a85751a7e1e84422879d0e7e4c9c2648372815315c4765866f0f4101b603680a914bd01b6036862114c6292c315862514b62c9452e406d94961b4403680bb14b2012c53080b3143627c453180ed14ba21644df8a070d560e545ff40b3817629640768a5d0ae2298c03689f12002211442380b30f3a26fc07c838300c227645038a3d063644b48db819f019d03e6531806d13e2400405989bf0d5602ec52c80ed14ba0e447658275001a27648218f31042a0ba43f540ed80da298c52589f101b2281a059c8450f1a02ec52c806d13e241ec05940d98d560e5437588450f3a48cc09a90b8817701b44f88a630d56292c36880d901da298442c89bf140e0e5405d86eb108a1e7491990b9255e09d40cf92f314b902ee5258a630c420bec52e8625017503b6531806d13e203b41ca8a0681db02ec03689f114c61aac52580ed0dde1bac0438a5c81db20c453140d994c601b44f88a4b14360e442f08a6100ea))))) (q (q (q (ReplayFast.packedGroup 6 0x26427e806b01ba3d2a05ac45108c63d1c27a8f4a802301f47a68011089e3d1c27a84611e950046039807d09e6004c0478d651ace00446f384a5086216ec2df8f4f22ae4ba416882cb1e86051c79d4011802601cc03e84f3057a00947498f451e9a075c01980111e8e1294562802b01b6030c0ca800d0649004601180251d26011c05a807b0e3e0af40478f4909321dec00885a31d8a02e479f80c50cc200d2062cf4f0c5e03fc51a407d816a009474980131e8a011c0478f49004601f476280c51c1e031c03881071e8e379c08d4107857a00cc252850b158a10c401584951e8616ec1688f4e818f009474980131e8a011c0478f491e9a1264011843500f61c7c85187751e8e113402640c580fa3b1409880b980660b0c15f82c51e863cec7a7809b0e6501f605c82bd011e3d240098f4507a2009474980471e9a12640dd8095004604048ea890d0e8a374c0628e0f018e3954083807d1e7d041e0fd808f1e9209ac78a81ff1e760a940f6828a80fb0b0c15f82c51e863cec03e8f4e818b405c39280c481ff19a432e810680273d340dd80230026077c070812680271d74388848f004a004c74940c9804a013474940a19eee3bba047c08f01423d32047c4891caa032477d80251d2612147a280470226008c04780ff1c1d02860648efb0226047407b87450e22028206ec0dd1d89032606484891ca9032608980c90326128c2b3846308fa3db2064ce0f01be009474984851e8a011c01180c901ff379c07f40c98192009474984851e8a011c08781128193121408980330192044421a87991bcd044601980250226121474980c91c1e3d1402381108193064c064411d88d204a43cc4113822639547a580251d26122c0a2411382263bec09f8f4c822711a408e8f4b004a3a4c0a18145089601440894143828612147a241439e8e3d2c232814f1d8a009474981431e99053e7a580251d2600cc0c3808d00a205162768f44828747f43e18eec827f0094749803f004603840dd862c826b383c098c2711e7d04a62268451023b04747a440c3804a3a4c0e581cf01863bea08ecf4b1c1e00947498039004612242428e551e8a10f407f411ba4ba01ea089c109199d044601180fe821f3d3407b810b91961d1207cc5d70a8903de0128e93004613cc28581431d8903b613c8f4c8183009474980231d8a06dc06040c7804a3a4c8ea92530e89023e0128e930912028472a872f0e621c4404780e1219a1d840768eef018e372c3e88ec509e64752076c0232625031e7a38069004a3a4c01180331e9a0a240dd80992296469415e8ec5039e2f52062c02500f23a4a050c0251d261224009c0131ca9026627984fd00d6044c762407d8066026c7a680251d26008c69584a71df6347c07481bb1dde077c7bd91f680d713d427e806b1e9501c60128e931e8a01362768f4a804b01c40268ec5021602647a280251e9615dc707843d01f201f477d407181423d1c252804d1d8a02647a280251e96008c39287e1009e047421584f30aee383c21e853301323d140128f4b009a3b1403680a11e8e10ac2bb8e0f087a143c216810b1aca359c41985b701da0034097818102a215ac0388bd0809f12dc036404d81323d140128f4b004601340868eef009e031c707803d01ee1c7c85e80c52445031e0268111021e00bc0508f471aca359c25284511065013e088810f005e02847a38d651ace10d408d404d81323d140128f4b009e10f4026404f826e013c77780c7025201360268e0e82533bec04c8f45004a3d2c011807301f2066c392876126261d1c72a40c79e9a013c77780251e96008c65b90170e4a01f4707818d018d01f603680230066359c9098e550ad2430495f9290809f069c7a681c5004a3d2c27b813701323d140118efb009a383c0cd803d01f2013c38f8725217a1d840a281e106a20eac03a930d035d0136026807c81f300f487a40a18142395409480f91d8904a603680251e9602647a2843709f204a4096c4b7145104a6012813708121462050c0251e9602647a28437081201b425b812d004a3d2c04c8f45086e008c2bb8e0f24261c7c8518eed1e9902660128f4b004602847a3848f1caa12147a480991c1e02fc0294099825202847a380251e96116c04c812d9d8a13e428c8a28825302847a3848f1caa00947a58023086a10ec7078099120a09bc1388ec51df63c5479f81b700820a6c1b0411d801a1dc2050c11d0141049e2478e54823b0f742248111021e35946b3811b894a20ca012cd651ace009408e811b024e3d1402d83dd014218f4087861b060a22f42be8f16824f4b04707811d1caa008c7a681271e9212641e8812d02521f4a096c46b1e9104a63968bd6824f01b4012811b0f3214e4063411d806601b49608e0f004635946b390c10c3e047478a803b0ace12240218efb1e9a3d2415682a901ca06ec24c80951e7e3cec15f909c823b01b401990c10c3e35946b382af008500967a3806d2582159c77d8f4d023a3d1409381851d8a13f4012412780b6008c0968c2b125d047603685671df63d340dd92c11c1e0394144811b1e8e01a40118439007a01ec38f87250e5a428c00887610eea3b140f084f3030a0c4442e8f4321d60e4c4bf411b80da150406341098baa18f2083cf4f058a3cfa07fd21301be233207cc10b001a4a4207bce0f004601fa076c34311f1) (ReplayFast.packedGroup 6 0x412c06e8b6b0ade008c19d8b3081ff412c07f89fd0bc2037407f80230de635c482585e913e604245148fef070e2e2c54983f90679042682580ff0bd227cc4f5806b01b903fe2f480fe820f24642e9843d08763d5a07fc13b0de635c407f81070bc20c6c03686f31ae228a406e86cd145e0ccc265886509221ea44dc4107a4561c3a07fc6f30caa0374011827104d209bc00082430212041c07f4109804604ec3798d7120964a9408489051d363a8474e8437145213e473d81871cbd04261e087c109c1041e2f0831b00460ce406e86f31ae21e443c987cb020e28bc1538a28820f03743798269000216ac31580731ae2110c8b2810581da01b207fc3ab1d4a3e14796890519d241844678e6c81bb037403640f98de61b34340885881bb179406e813b14e103762f0865501ba0ccc37986cd0d3a1a0c09d8d71209603fc07c87a913ea290453790fb220903fe09d8a6481f304e452740dd801a04ec4ee40238046489c036402380461bcc3668687023e326c09d89568047037407c80ff00460c6c37986cd0d3a17a42f08a3914da15bc33240ff8de635c452440f981ba1bcc3668687023e326c4f240dd81f2037437986cd0d0e047c64d85e50bd217844f089d300d6276a07cc0dd099601b401186f30d9a1a1c08f8c9b0d3a04ec6b8831b024617942f485e101da24cc1a4804d0ade3102076c6f31af50376036811f0de635c406e8123125a07ac8e086f31ae217941388a4524160f0206ec6f30d9a1a1c08f8c9b1ae22752011c06d01da179482580dd0de635c44f6813b004603e436680ff0bc227ca07fc69d096e1ea44f58287136503e609d904b13e9037608f80dc81ef178457640eda09627f206ec6f30d9a1a1c64d904b1399033e00689e081931b0406484e3019201b4431910f106a1c5c25d910302dd032629085e3147e29248af8a42818f36044ef40c58e72387a061c0c30c3e0314003c00720810316689892b0bb6031449a86a700d6258c1ab896c818b24ac4d48969131a15bc18e884881871bc40618dc11281030e49585e5128e0fe44a58e210bb62512060c5e1145d02fe2f28a34817b0e5487940078d9e001a019c6a1006502ee0de922081731b3c32540b583fa206a050c43511d902664f58a2f0bc228e451b8099005a08bc91685d50bbe443c41a8717146a28ac0b080a08133443c41a87170bbe28d404c81c10baa02860f48656813317542ef8a35067e20d438b809901422ef47ed8abc814328d4050801321962ee2050ca350c4218ac0f491f505422ee204ccb9316ee2a8417790cf0baa2e3204ac6af0c560e4489e408f872a02ea046cbef13bd011e10e8571063a09dc88c8f090b321e443c58047017a202c3cd829f053a17cc2fb8afb01c60b4424d81bf21f101fe183838100fb2204036407b8ace07da038c52d134501be1c0806e80d718ac14291070cad014e0258051801601b2026c32512ae104c49640338d4e1ab46194031830a4092015c4bb00d900a631290d4804f291c2098a36804b00c400f823c804727e431589f480270e341d140118d420ada000c0110002004c2248f4480270094749804d0022114c00040118026383c00080111df6023c7a48095004a3a4c0118033004e3d1401484f31e9a1264015843d1e96142c25285671d8a131c08081c501fe19a468680e71e7d00a6014802b80563d32014c001005210c40138f450026383c0088efb006610f47a5856701f2131a015c0251d26004c7078039004601fc0478f490932009c7a283d10e3e1ee42354029894a0002013c001004e13cc22340278002111c0478f4917f63d3c24d80251d26009c762850f1e9a154401480a0804f123c72a8f4d0026383c06f80251d2600e401181c502164692009c00100223bec22880130ace064c23e823a8027000422880711ff2014408440018002004c7a380111df6023c7a480251d26008c02985671e96009c03581870056383a035c0111df6072c047802302be09fc497402780223bec0298567002601ac01380111df6014c0198013039601ac0f78025211a159c1198e931f6e460c35e8d851e722c641c3839b098a0e8c7f1834880d7004477d80530ace3d2c00080131e8e061c0a88e0f087604b2029c00100223bec00981cb011e3d247a380251d26008c019900903e2383c0c48f4b0057014c72a848f028900067a38001017e3d2a013c0251e96004477d81cb1d26008c01981ef02be412c84685011631000627980111df6004c0e580250066359c9518189004e045c08a80cf0001004e0478f491e8e004c3a28dd31f1d004e7a38ec5004a3a4c080802301d900467a681bb011e3d240128e930046004c7a28047002200ac035843508c611347078f4701ca01ec396832880d701f4015808f1e92004c7a283d11e9a12640468f4724f601aa046c08f1e92126404680f724f61d12046cac507ce00bc976406b8022023c7a48f4d093206ec04a806900d6452a03ec08f1e92004c7a283d11e9a00947498eef23ee1d6417b92dc80d7039407481348057004c038401180263d1406480111c1e3d3403e80b5006613cc0358f47158a007c04682bd094a00ac06d818b01323bbc06081d11caa3d0c16182c924da3cfa04cc0111c1e3d3403e80b5006613cc0358f47158a007c046818b1d8a023c7a480131e8a0f4408287d525b901ae7a6802509ea)) (q (ReplayFast.packedGroup 6 0x29da05dc5770a16042204cc53900d9025616e8dac81271aa41ca903c800f05dc0038a30811b003401040079472024c04a808d02e6003454385e5146a001c1988fee812705cc2f2809914020e5418d80950d4e28d431580d101262114423878d0f3a201c3cb9077203e2bec1af835b06ba011408181ff048606f405d87510eaa15d46f9811107b64bd204cc17900da27ac515817323ae18ac32a83330b4604bc1928ea508be32143478138812b02fc6de8a35012a05cc04c8f81043a0c6418e8b210d6e052a05fc00d13a5025604a8175145e15bc00686a702e636f451a862b1b3e2c040a18af5020a34fc1918a29108a132c39f409582e6025405f408d8c3e05d451780c101fe00345808af5150e2c2c1c68183146a0bbc1d787b10c22201c04640ff81fe06020c1c6e30daa198c0b940ff82e602fc30f80ff157a03045de925f102e3f6a07fc61f018203fc55686111776378418e8b7681ff1b540b986e301fe198c51a40ff8c3e26e41aa86250c2228ca060c61f018205cc02c86e301fe2f144ef40ff8dc603fc0b985db0182186c5178bc516922ae46cf8c008303186c51741778bb605ca060c179018203fc02c8175145e2c2c5a7831b1bc2187c55e41758bc205ca060c173018203fc0ba805902e6176c5a38b090d560c6c6f086b306ca2ada0bac5710c4a03fc02c86e30db605cc3538175070e2e9c6f691eb07860d2c40382e904ce37cc32c8001103220541a98801101e3f7c47786e909f61efa0bac6a70d6503fe30f81730d6e016436a810502ea22c407f802082eb05dc0b985db020a2fa42f08a2f02ea05e440980590dc61b6c0c08ded043a277c57a91eb100e3b820c0c1730bc228bc2ed805902ea30045c68e2316110416082800e82f302fc0b9417782e6030402c8175161630345c98e23157905d60b986e3178905ce51b817300da05d45178a390096034c41a87171466440c25d8a3482eb28dc0b98a391466177c88788350e2e440c51a417380da28dc0b98bd1001628dc0b9802b17a2003451a81751472274c50a8a01028e3fcc00982ab146105d651b8173145e003444289b882e7177c2bf85d5027228aa0b7c5d5260d05b60068169937a275c91d8a4c82cf012c4f9415f896e00620adc5ab000103b66e680ed1c9a39720acc04b149905560b18be102f1054e356821a829f40046a084a107220c6c3db87930e360ebc1d89077205a03a40dd8126828f034c420883481a71b2488780d310c61b1435186a10bba30b2069c6c50d42443c069814718a9034e88780d30d92147488786c117fa053c21440d394ae1b2488783c9084a034a0a3c6c50d421b2488781472331053e0a88fe50c51051e1e48a56828b1a64105414396160e5457a41418cf61a6493240918122243209fc091065904f60488cb48277024485841358122093a098c09116f904b604882cc8257024484e412981221cf2093c0911f2104760488d02823702446ae411781221c0208ac0910df9044e04890ea82230244382410f812220ea086c0910e0d042e0488828821303746dd41058a6e01b207fd13b00d903e600689d681ef141c88a40ed9b9a172c14c8f1c81bb13ac66e40cb8b7617aa03cd25500f1024e3558e2e808f02440234077870201dc17a4091801a024c048910f11761b2446c84eb0195024e417800d10ee1e7460b887e812322b406e888310fe03b4048809306f61e8c425916f1132176c45340ed913e179445340dd80da229c007853f00b221dc007854310aa048c43f80cb9922305a04ec12f065e01f204dc09b013a032c066928480fb337466f86e480e3397c2b54023924a048c4e6400f8bca0034007904b004603dc038800f2096008c57880dd0de635c457385e900d62b92011c00f004604144914023801e0374011813b0de635c482585e901da2c4403e8b0a81db412c3798d710276008c06e80710bd203b403e800f13a503b606e800f0de635c47f7839515ed01f60b1813d01d901c6006810500fa003c06e802302761bcc6b8904b15de248c09e807101db104c29382291dca4834757407d801e1bcc6b8800d161d003e082800e80e317a451a400f801e17942f485e100fa0ccc01180ed025e3a6c51a83f900e103b61998023204101f62f2807d001e0ccc06e80230de604ec6b885e90bc245345178c250826243c076928f1d5d03b63798d710a3e309203ec3f1001e008c825807d0bca03e419e8a9880fb0c6c06e856f07e2008c7c48338801f037401180ff07e201f400782b90cbd003e07f86f31ae217840078c150de61b343429216801f1bcc6b880ff001e17a42f08a2f0276453406e86cd0d0a104c0f19217132101f62f480ed01fe0fc406e8b950de635c409d80ff229a003c06e904b13d617844ad828f16a1003e084827100fa1bcc6b880ff0bd21784487810904e2042c825800f06660ee4947819682173c4c03641098de635c482580ff0bc217a4487814106664a3a076c5e900da042c3798d71027603fc8a681090666008c3668685209603b4750805b241a04ac0868fad02fa3b5409e85531831042e07686f31ae24592084c5e120962d8c06e904b16d615bc07f83f10de616543f887fd0d9a1a746b88b590bd22d3c20985b1047e1fe43e6810901ba1bcc6b8904b16b2104c03980ed0882149c4af4109a0962dac0848215043a09cc1838a9c8213) (q (ReplayFast.packedGroup 6 0xf4232826f1b76062c00c82691b86000428580370b5636ca01ec03b00061a6434b803d0bd609a413785a3006e062c6dd403d8006119c6dd4031805e000c33c8697006100ee00184650d321a5c01d802b0bd500ee2d1800304de1194017801f04d200dc0428dbb1a8e370c67a8dbf1b22000480784a1038a04ec69640378006007c0758d471b2200042af8cba806309a40a0402f80da12dc00184bb003e364434c8697000e09bc01785eb1a8e36cc13485a30002157c92c8cbb016e1dcc0758489079e10dc3e38db71b76125c0c580d70839000e015800280331a5c2608dba80131504036400380da12dc0188003003e1a6436c8697000e00dc2f585a30012322c6508c7f0032325c21b8c99094a16ec2e08ca919064964036855f0ed631d46e980f10912327468e8c87117e15aa00ccc7f1942007c64580070d321b8434b86df091e006415d8c7500da0a6c3a184af097a0284397924d197a036c92c82e1190500260018037000e00ec01e8d5b087a353c004805b02e900f634c8697000600dc00f85eb0b4600ec2e085bb0062010401e800900ae016c275807d19b100f60038031006e1a6434b80030bd6168c01d85bb0b82010421e809d1ad64964855871f007901062528063003e368c6f78d7301ce0b1405a855f0ed632f46648dd301e2122402b8de91bb2347424d8d89022606cc445403b800e027c0568dba806f1a6434b85eb008236fc0188c8f006e000c00f8f2904e6351c6968d9112ba370c93382e1007603940dd82c5036a133c060812a8083000c00f86990d2e17442f540378d2e159c06581890a9d00c6647804108c200c402080370006007c02e80b1019606544ae807881971a5c07d8567098e1514252824081631a5c0588567200d02c600f895d003e001c03c81630ba202c406680cb1ba9033600f80cd1b2a34a46d48cf1093e0b4408540cd80c648e438f80cb1b8e34cc6ef849f0259032e34c869b02e501e634b82410a950176020869700f2152c285800700ba02c621c8db280bb00dc001801f04e617446d8926700b901e600380310076010401b8003003e19fc0b1907f031225742e8805d1b6610e46e38d991bbe34cc0dc813c80bb1b8436c801f07861a5c33d86df0cfa1214301855102fd00c602080370006007c34d8d431a961184161800700ba354c21c8d4f090a123c6ab8cb3092e02c4675803119a601e40b181891f9a06e469040798d2e153c2b380791a4102c600f8d4305861a6434d81c31c2a3f3480e8cd280bb007c4ae4041806e177402e8003000e027c6dd80070006007c0568c8b192632641618069086e325c242848f193a31d424b804101c60a6c05281c7194902b6003801f0dc21a5c36f843d087637546ce848f0576330c14d872702c6028204fcc7f1aa610ec6ad409d803e322c21e8d9880bb017401b407d99aa157c721405d803e000c4ae403d8a5a48e201bc6990d2e03fa001c2630005002634c8bca800700246d88c8f00c6007c6c880e70d321a6c00082c108b201740018007215a36cc24280b7087600946db80371b760a4c24b80b10e4e029469681d910790026647803d00fa370c00f8d91013a1a6434b82630002000c252844f000e17ac21e8dbb00121e642a2854b1b6e159c0b1849b1b7e34b40dd81308013168c647801f1b22039c6e1867f09e6142c6df830119ea12840e2800902623adc6d680c102ba35f204ec07d003e1b8436c83cb01f6323c1318001000612942278007098e10f411a4003803e36440738dc30d3219ec33c86971ece36cc21a800280fb007c0178d91191e36cc01e8439000e47c4230871f1b76428c7768dbe805f1a6434b844f0195007e088804f000e027c21e807d019a02b434d8307020a12947588ac5005e007c099830b10fa01cc34c8697013a0a341d08094815b02b403e409f80fa013c06686df060a015c6d8407d9b66013c003843900e6027c082866924de2e1403e8727016f36c42478cba813b013c066869723a501f60b1809d00f9027e1368293013e02dc056c0cd009e2b1400f80fd0dbe02b418240b784e203f4082804f000e033434c86e10db21a5c334926f05b22e1499284a7049a079c1e2856b016e12542a58195078e4c0c82a8cc318ea10e4660409f82860a4c0a5809f009e033436f83051b65052e04f8409022201cc1698105009e033434c86e10db21a5c36f80fd0cd20c5c9378b85094e09340f38dfd0ad60f14249854b092a431496393028287351c14c8d7c820b013c34c86df0031035e6df84fd19e901f66478d2d0dc21b6436f869b02e201f204ec6790cfe07340e5836b0139033633c867f019a035c0828368822309c46474105829603341cd811102ae035c0a181048223035c06686790cfe0db206bc0cd04b20412060c0c119e90336133814b060604140b580cd01ae04420b5c14b04ba04142ee816b029602741188358813b1a6437086d90d2e1b7c34d809c82eb13ac669416b8626052e08285d902961a6434b816b01fa1da404a41738ee24c0a0b5c16b029605cc0e981cd04da09c467a8d47191e3bdc696417385fe0e9a0b5c14b0d321a5c04a414b8296055c082867f0601052e33c867f02960b5c16a83688297041412c81438bba1a6436f8019022319ec33c8b8502f5041634b86990cd203fe02785ea80fb04bc03e40c1991e05ac69640bf841a) (ReplayFast.packedGroup 6 0x6e257801305fe089430f809b004211ec00d8fc9190a15546a68ffd0d2641fa00ec00d0096034c00e89df106a1c5c01589e12206279200ec02b001a278402580d3106a1c5c4eb8c850d1e2e9200dc01b0076239a009c06d097601e402580d3105e1e347f5800d003a004c71d84ef1511004e03c8013003a012c56c800b1595007603c805300a22b6c00e8aa680a301e402580d3106a1c5c02980510cae20bc7f58ad50bba017671e800680a301e402585a300c6017200ec0510096034c417878d2232087c03c901f00a61e747f5882d06a21a7c00e80ad00fa0172056c69f01a620bc403882d0ae218948f09149099211a4040c551004101f612c8001014e311457d81030251014e029801280a3004c025800d00f22a2c03e805113bd01f602591ef01a501e6009804b01a620bc4038feb00da497c03c807d001a002c4ef80c71c7618943138623163a09640008aff1dc63af43b583d124f501f602580d3015a20ba03cc04b01a620bc92f80cf00961c8c069405985da0e2a00ec57307a64782009c06d001a0e1402580d3105e3fac2c880210da20204009847b016e0fc42ca856d0039004e006838500b202d410e80210da202044db89cb136a27144e386250025016600683850096034c4178feb0b22016471d859513be15b4367807d017205a423d801da55604e42d486bb003a083c2ee807880b302d400683850096034c41788070b220fc42c980b913be275c368808100b102e60b480b79f8a0b9a05ac00d0096034c417878d1fd636042cb859b0ada19cc1f8833713be0b9c01040b1858a0432057c00d13c902b692f80ce81431064050806d03d6079429c815104024a5a050c06d03d6012c00f81d716d62cec5478928813f187c03b405781a6015a04ec543124614fc73880c318d1025e738802312ae367c94a40958bc6015a001c00301a9024e00180b8811f000c448408980062542040c003195901f600192cc80f3000c19a40438006010a03bc0031c8d01be0018ffa80d7048c4e74047808e0d8a031c1db01a501765698ad9028e2b6a02dc12306f23c7a02bc02900ae016c010857f0baa04e202dc0290baa4384003852b0d8620b47ef805700b627dc53d8a6f017e02f4506405b801a015c01485d5000e14ac02d90e10d8620d438b88c70cad016e4f08a7713f20f64538405993c227944d889cf04ee48c202bc5df0053012c014801f13e500a6003805900ae00a4025852b00b620bc3c68e71208d016e82492988053012c014806d04621052014c1670052012c5368cfb141100a602b81670d4a0564025805b0056417c3638a6d106a20b438b879514d201b41188a3f0ab6156486580291a4a195c16286210dce3f248778acf03fa0bc4087405b80da000c1c0861f015e008202bc0590096276a01dc1a90c9100c688c831d007500661c680191fe500be1778cfe8043008452a803100da475c4f781d514a600bc52b839100ae0ebc3da87170cb5015e07c8a57005e1aac1c8831b00da00c42a186f105e6015c33590011a8218c42b581d70e960ec43c787b3024e1e5c0e28ca680af00bc52b839100da00c42a180f9108a211c425878d0f2e1edc81f8ca70762047c09b81d7032d01060108a54806300c4497403d87f2001a010c0410bda295c010803d149a03e4863802f0056294c0a38a4f04b200044088ff31409010652b8021007a2934069882f106a1c5c7f58a511c7a440c00385e714a500f601085df14a600bc069882d1fbe295c502916f007900860108a1902b2177c52b89ef14a60e448a3803d8baa293a01dc8390f6e20bc3ce919f226a02048be4031801a275c018831510d22812018ca55006217a40034031806200344eb8a55062a14c4363882f0fb200ec09190570cea13c41fc85d5149900ee527803114aa0c5400685310d8e20d438b89d702463c7c38982150cea1c641f883f9149a177c94f8a53256a2942018c06d1a2600c451d8527086a176c9158097149d00c60368537147617942f085db14a62934527806b14ad00be50c802180da00c401e802f0042295406988350e2e440c52b4031806200ec010816d14a900f6017800b14a100ee01d802b14a500ee001806d0df200bc0108a5501a620d438b8a5700de440c52840378006184c3678e4700d9008603680f9005e003c8eb892f001a04bc29b812319be2224010402f806e00bc52a4037806e056403b806c806f056452b869f006e00344de89d713de0c6c5d7879f108e28140479233017a09d431091f514a100de0178a5502b200c62ef8a52805f00bc007806d0a6e28ea017c00f00da150c52b80f913de24bc891831b0f161e540498a04803f0d440258a1d003e0d440258a6c803f0d4402586a5003e0034362882d10723f7c0a789da803f01b41c8914709760d440258a6880331a7c1d18fd722e21c543198045052a237a001c003006215dc001801f0116006428e802f0cf21a5c33e84550bba09a46e18db30a2e056c4d3403181ba006200fc007003200bc001801f1b86364416280371b6610dc018826f0caa351c68380b6806f000c00f802f1b8600dc00c86990cf219fc37086970dbe1294134803b24561e6404490e51b6e138c44085ef1afa00f40c380f30602025201ec0190a3a1b642b5403b8006006428e86790cfa02ec28a403780321474001928b0211006601780030076)))) (q (q (ReplayFast.packedGroup 6 0x176c006800b0df20eac09780211d36159c9158ea319d23a1c74e849d037601a400f8df920c209c413782691c863a5c74782fd000100862f4890f001600340978cdf001e14dc1d585670b92123c2468ea31d0e37e4721815f01c206ec411808d02aa1db2005c00d004207ac01d85e5001a00840f5803b0016008c79c802d005f0e54013402d801a00840f5803b0bb6255c6348f3906924192010c00d0006176c00785370052255c79c800b0046009c0108395124600ac95d80d1108e1e5c6c189d48043000c014800b0df233a400685db0bc2025a005c00d0052361400785370bb61794005808d06920082014c543001d009e03589268043117c6e24007881a001a00fc439000d007621d8006803710f40034019886e001a00bc413000d005626a8020802312943d5400980ca0242001c06d0082006c3688027013e000c014801f003a0e340048fef009100260208009002a006c00e8087008611ec2a886930a5241fa004c011003a009c01b801b000600a4312800900da0104368809f003e0e3405482750c3e006435986a9002e31cc159400380da0104013861f006e000a013c06d004e12ec014402780320044004804b043a006c020806d004e005400e80870086002c017801e804f006c3128011001215c40258019005a011c00e4019801a0062008c5df0052175403680410caa012402a85e300620d1c00a8575004e004401985ad1002206495a40118aea09fc1e484690022427c6f94027809215d4020802704fe11a479e4027804e0122018c62105f600c202ac65500820034097803b00aa167409c805680ab015402bc03108be3a92029cfcb1f7e3ccc7a985b91f8501460038119029a1cd45474009801229aa025c0091391009e0048026809300245394043801227ea01dc009163100de00487ae8063002459c402d8012228a014c00914f9007e0048a24803b0024508401b80122a0200cc00913c5005e0048a46802b002453c40138aa60082004c029002e178c00380090a6208bc02b8835100620bc3ec878d005a48b42ea829300a2004c091805b0042058419c831f0cea0c84278804907e6088c3b18115023622ac44e92d31129002601480170bc608bc02b88350e2e00b491686d30bbe175430e800900a200544978161127a24d449b80190166249a00bc053001300a400686c100121874117802d012a177c369922d002e1af4172822d0df607d4597814505c5005e01480090bc608bc02b88350e2e200c0288007012a00b491686d30bbe175430e80150042058400c80171492290452180b31405005e01084cb003629ec00b8a7e8037016416f910314dd00665138a212206288a004c009003200dc0144019801217b402880130086006432a801b01a628740188a088037007c0b340198012010c2f68051002629a450e8019141100260098a6d007601d400d801d0026012c00380a1019229a43128009042d012e009852b14d2287490d8a088037010c32a8013111e287489f801a8087004c536401b8d3e00a414983a31d66312438a84a10376006a01dc07f0053008401d804b005100ee0148095008600a42ef805d141a00ec507405d8086443c417878d0052177c028901f0bc61754003852b09ce008402c821300ba29bc16f8a4280bb0c7415a832b138501668878835100620bc4038a7114ee225c55484d51489012e2bf804a808700a404a80290bbe29fc0218a1300520704069882f100e1e34028831d203e139c2ea805914ea4b5453d4043944e010c02e8aaa8087034c41a8717105e1e340148051063a407c2ea804309ce3f6c02ccad7056a2b6a021c02901a620bc3c680512232186c2ea901f024a20e43db8059063a1e742ef80130bda15fc02180f511be2bec1be8021070e067c5ec8c9480bb18640694031905e1e34018402980da00a4028801314da3f5c504402980ba014c009811f14da41244e0882f100e00a40318a1d00162824533827721e200ec0308a6480c7004c028805d14da27046c68a0880c317645344029802627cc014801f011615048e0405d80da14ac25b800680a701440098a6d12661a7c4348a0880a3003400989db001a01444ef809501a620d438b80af0bbe440c4f04051801a15fc4eb804b80da0bec95585df095e05ba021c57f01a620d40108717104e442a01dd1ef221d00760098a66803703a4058401580ee01b2009c0130096034c4178feb009e0172009c01d0096423c10c821f01a620bc7f5804f000e0fd4010801506661e743c6835100260a4c00d901f00da44941e48a43007629bc12c800100ce0924053876b188a040c08b403b803a012c069882d0ade054a00dca0d002b00741a6801b02c6013c003801d0096034c41a87cb105e1e3400982930a560fe4665843f088a008410f82190e4e11ec01d80150642048419c403b9f46123c733401b802600ac30f809b00da013c02586c1044a006c028828311ce010c01d805280871b3c30f806102ae0aec0218f41201602ac044809280a71b04009804b009e00ac036801b00a209d430f80d3106a1c5c2c8897d0a96014c15d85eb22ae188432b8eb880a700ac367804f0026187c07582a9091e01bc0278007003a012c06988350e2e20bc3c680130526164436085eb0b46455c12c85bb0c42041c062824b0cae49841608c7b048d014615884891ede311a01dc47b0041) (q (ReplayFast.packedGroup 5 0x38a47cc803920c601f41df8f0280370034002805d025e25d412f906300f90066005800700120014020805d00c200347688ecd009a418c03e89748017001402e800d000e008c4ab8f3900120104030801b0002006400585ab1d9a3b643e0802b09c10066002805d00c20064768401b81d600343c2826104ca03b41589294803303ac7cc8e6520c600fc03e8f0302ca06dc0a4400b92ae013400b85ab02ca2b0c02b400780120034002805d025e01040308e991cf61f04831843100fa3a7474381b7000e03ac137827104d2390c0158e8f1d2e000407184e103fa04fc7524007801a001402e812f00123a64831807d1d0e010403087c108623a7473d802d1bf23c84072892302fa123c751882309fa015c520895901b2001c09a4009800a0104008800d000a0174004812f00c2010473d800b1bf23a740168567091e3a8c7908e8712a613f424e892302fa015c4ac811d01b1002e0758e4304de09c41348e8f1d2e45ec00040099e7200bc0114005800a01b402d856a800b01b42578005009e00a4019802b001a3db40208431001600c400d8009033205cc00e4009803600a4027800b006201e4342804102c600cc137818d04d2000400484850101002600c8e9b1e4a3b3c7d3810103fa011427b81c50012001c520401b8052013c005803102c63b447d784f7038a006c1378085031a09a47938e9d000207f4022810100120f3420384ed1f41006e014800d033238a400d81731f4100c60f2804100ca01bc487801d1c52006c7d0401d80320074713400b83ca010402780291f723eb401b800b00ca01bc4878030801701a402780331daa071427e8a41000e002a01bc04f0052003448281730061002e76a816303323a8413782690202469479580010e8a07f40228116800b0014020806c800b013c0158f6d00ee012c07d805b00e200cc218800d00d61944097800b04d209bc002400b9bfe019c01b4005809e00a4019802b0106002c002805300a23f1c00c8fc080a3003409783491d31002e005805080070274001407d8016240a03dc00b00f501e689d800280ef08cc001407580161c0a037d317000501ae00587d680cf002c4aa406580164032031c00b0709018629f800280bb150c001405b8de2000a02cc6b70005015e0058a1680ab002c4e8404b80160e82024c00b1609011e0058bd28087002c0c7401f9e06382400f8f008083344c001403b8d4e1aa452040298bc2000a005c06d000600a400540379c4a3e7400e801b1f3245347cb40338bb6000a018ce2d1f4a007c7d6402d801e3a6a00ac015002500867188fa9003e3ec2005c5e10015003e6fc801f1d39002e00785370bd2) (ReplayFast.packedGroup 4 0x1841a88349059e00b47218df91d1e243c06f837500de01ec4ba401b80160034002806d00ba001c0978003008201640d08029006601849028025158a006601683490041002e006800500da0174097800300660184075827104de09a4000800b252a0d241b840178cbe15bc3f88feb0ffa205c2d6910b002e015a00ac06d006600640148041000a147400a8ad715820c34568401580da00a40198041000a018419e8c2718c20054023401980da01040028061001a012458e8a8b1622005617780171efd000e0368003000a01740068f39025e010401980612456003c74e8e9b0b9237e424784851d46390c74f83d50145000e149806d005200cc020800500ba0184006861f2456003c0048e7112ae31a40018027064e048c1c68054801301b4019800500c20104915800f0052057c006805d025e3a6c74e80690b9237e403d848f001212bc25e8ea31d0e208c721849d03761c9c0528f21057a125401a8ec8801f0034002805d025e00a4030803d1ce2003c075827104de09a4005800080270044247802c8017001c1a88e971c86017c747400980e6254c072848f003d001e0028007001202648d5801480130014004805d00d90026003800501ee3414009400780da00cc020800500c248ac002805d001a001c004804100c2002c00c801b009a))) (q (ReplayFast.packedGroup 2 0xf400b40078082001403080128003002c006800500da0174003812f0006010402c81a1005200cc030800119de09cc02180ef0862102c00c40018002002c006800500da01740978003005200cc0208061003609cc02180750862003c00e8ea51e720d14738401d801a0014036805d000e04bc01480330082) (q (ReplayFast.packedGroup 1 0x10401980290006004c097800b0002098c1338ea51d2e3a3c0038011058a390c007802d0536341c00a848d0011004e79c9295069239c44ab8c690076) (ReplayFast.packedGroup 0 0xac001806d00b600cc006800108be018c0474001801a0014036806100ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35093 : (runProg 6 (evenMask 217) (s35093,get4 s35093 0) p35093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s35093 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4967 u14 14) u78 78) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1739 102),Z5698,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2761,Z6758,Z2761,Z2761⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4070 u14 14) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1050,(R (R (R Z5056 u14 14) u78 78) u127 127),Z1050,Z1050⟩,⟨Z1914,Z5976,Z1914,Z1914⟩,⟨(R u121 Z2954 121),(R Z7050 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4630 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,Z5340,Z1212,Z1212⟩,⟨Z2212,Z6220,Z2212,Z2212⟩,⟨Z3319,(R (R Z7445 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z573,(R Z4869 u48 48),Z573,Z573⟩,⟨(R u126 Z1541 126),(R Z5517 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6460,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,(R (R Z7691 u28 28) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R (R Z4987 u14 14) u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1793,(R Z5800 u48 48),Z1793,Z1793⟩,⟨Z2825,Z6832,Z2825,Z2825⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4112 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1103,(R Z5223 u93 93),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6014,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R (R Z7133 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4734 u14 14) u78 78),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u57 Z1245 57),(R Z5419 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2245 42),Z6294,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3352,Z7518,Z3352,Z3352⟩⟩,⟨⟨(R Z620 u14 14),Z4890,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5568 u48 48) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2611,Z6512,Z2611,Z2611⟩,⟨Z3594,(R (R Z7741 u28 28) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z928,(R (R Z5024 u14 14) u78 78),Z928,Z928⟩,⟨(R Z1842 u52 52),(R Z5829 u45 45),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2852,Z6880,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z319 71),Z4334,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5284 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2073 104),Z6070,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3071,Z7193,Z3071,Z3071⟩⟩,⟨⟨Z514,Z4775,Z514,Z514⟩,⟨Z1320,Z5440,Z1320,Z1320⟩,⟨Z2286,Z6356,Z2286,Z2286⟩,⟨Z3390,Z7582,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4931 u14 14) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u92 92),Z5620,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u116 Z2649 116),(R (R (R Z6560 u28 28) u92 92) u111 111),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3645,Z7775,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z4018 u45 45),Z88,Z88⟩,⟨(R u84 Z999 84),(R (R (R Z5040 u14 14) u48 48) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z5856 u127 127),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R u104 Z2914 104),Z6988,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z336 7),Z4490,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5313 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6136,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u126 Z3206 126),(R Z7262 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z545,(R Z4813 u93 93),Z545,Z545⟩,⟨Z1379,(R Z5490 u48 48),Z1379,Z1379⟩,⟨(R Z2426 u48 48),Z6404,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3472,(R Z7620 u111 111),Z3472,Z3472⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4949 u14 14) u78 78),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1694 65),(R Z5652 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6628,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4973 u14 14) u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5702,Z1765,Z1765⟩,⟨Z2770,(R (R Z6783 u28 28) u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4092 u14 14) u45 45) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1070 u93 93),Z5205,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5984,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2958 121),Z7074,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4636 u45 45),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1220 84),Z5358,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2223,Z6240,Z2223,Z2223⟩,⟨Z3323,(R (R (R Z7450 u28 28) u92 92) u111 111),Z3323,Z3323⟩⟩,⟨⟨Z579,Z4873,Z579,Z579⟩,⟨Z1554,(R Z5523 u93 93),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6478,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z7699,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3841,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R (R Z4993 u14 14) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1805,Z5808,Z1805,Z1805⟩,⟨Z2829,(R (R Z6841 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4116 u14 14) u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1110,(R Z5232 u93 93),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z6026,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),Z7141,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z480,(R (R Z4738 u14 14) u78 78),Z480,Z480⟩,⟨(R u121 Z1265 121),(R Z5426 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,Z6306,Z2252,Z2252⟩,⟨Z3359,(R (R Z7525 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z638,(R Z4897 u127 127),Z638,Z638⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5576 u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2631,Z6530,Z2631,Z2631⟩,⟨Z3609,(R (R Z7747 u28 28) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5028 u14 14) u78 78) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u116 Z1847 116),(R (R Z5834 u45 45) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2872 u127 127),Z6926,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4367 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5292 u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7238 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z520,Z4782,Z520,Z520⟩,⟨(R Z1337 u92 92),Z5450,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2291 u106 106),(R (R Z6364 u28 28) u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3427,(R (R Z7591 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4935 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1657 u92 92),(R Z5627 u45 45),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2658,Z6572,Z2658,Z2658⟩,⟨Z3653,(R Z7791 u111 111),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4038,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5044 u14 14) u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨(R u116 (R u104 Z2923 104) 116),(R (R Z6997 u28 28) u92 92),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4500,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5319 u45 45),Z1182,Z1182⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6176,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7279,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4825 u93 93) u127 127),Z550,Z550⟩,⟨(R Z1389 u92 92),Z5496,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u104 Z2500 104),Z6416,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩,⟨⟨Z801,(R (R Z4953 u14 14) u78 78),Z801,Z801⟩,⟨(R u65 Z1701 65),Z5675,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6658,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4977 u14 14) u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,(R Z5706 u127 127),Z1771,Z1771⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6810,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4098 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u93 93),Z5210,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5992 u28 28) u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u121 Z2962 121),(R Z7092 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4674,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),(R Z5389 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2236 u111 111),(R (R Z6256 u28 28) u92 92),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3328,Z7470,Z3328,Z3328⟩⟩,⟨⟨Z587,(R Z4877 u45 45),Z587,Z587⟩,⟨Z1560,(R Z5530 u93 93),Z1560,Z1560⟩,⟨Z2560,(R (R Z6494 u28 28) u92 92),Z2560,Z2560⟩,⟨Z3568,Z7708,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R (R Z4997 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1816,(R Z5815 u127 127),Z1816,Z1816⟩,⟨Z2833,(R (R Z6847 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z303 7),Z4208,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1123,Z5244,Z1123,Z1123⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6044,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u57 Z3034 57),(R Z7155 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4744 u14 14) u48 48) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1277 121),(R (R Z5430 u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z6316,Z2262,Z2262⟩,⟨Z3376,Z7533,Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4921 u14 14) u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5583 u93 93) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),(R (R Z6538 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3615,(R (R Z7753 u28 28) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3947 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5032 u14 14) u45 45) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z1851 104),(R Z5843 u48 48),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2876 u127 127),Z6953,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4402 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5302 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),Z6112,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7250 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z529,Z4794,Z529,Z529⟩,⟨Z1341,Z5475,Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u111 111),Z6372,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3441,Z7597,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4939 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5639,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2694 116),(R Z6592 u111 111),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3663,(R Z7837 u111 111),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4056 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5048 u14 14) u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1897 u45 45),(R Z5871 u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2945 57),Z7003,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4594 u48 48),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1198,(R Z5326 u127 127),Z1198,Z1198⟩,⟨(R (R u42 Z2160 42) u58 58),Z6190,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3302 126),Z7326,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z557,Z4833,Z557,Z557⟩,⟨Z1393,(R Z5505 u127 127),Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z6428,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,(R (R Z7648 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4959 u14 14) u48 48) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1712,(R Z5679 u127 127),Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),Z6700,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,(R (R (R Z4983 u14 14) u45 45) u78 78),Z873,Z873⟩,⟨Z1788,(R (R Z5795 u45 45) u127 127),Z1788,Z1788⟩,⟨(R u126 Z2813 126),(R (R Z6819 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4103 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z5219,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6002,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7128 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4711,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,(R (R Z5402 u48 48) u127 127),Z1235,Z1235⟩,⟨(R Z2240 u111 111),Z6272,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3337,(R (R Z7502 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z596 u92 92),(R Z4886 u48 48),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1578,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1578,Z1578⟩,⟨(R (R Z2585 u54 54) u58 58),Z6502,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3579,(R (R Z7734 u28 28) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R (R (R Z5001 u14 14) u78 78) u127 127),Z909,Z909⟩,⟨Z1822,(R Z5824 u45 45),Z1822,Z1822⟩,⟨Z2838,Z6855,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z312 7),(R Z4252 u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1127,Z5254,Z1127,Z1127⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6060,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u121 Z3058 121),Z7173,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z497,(R (R Z4748 u14 14) u78 78),Z497,Z497⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5436 u48 48),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2275,Z6336,Z2275,Z2275⟩,⟨Z3384,Z7546,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4925 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,Z5593,Z1635,Z1635⟩,⟨(R u116 Z2644 116),(R (R Z6548 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3620,(R (R (R Z7763 u28 28) u92 92) u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5036 u14 14) u48 48) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R Z5849 u48 48) u127 127),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6972 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4419 u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5307,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),(R (R Z7256 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z540,Z4804,Z540,Z540⟩,⟨Z1361,(R Z5480 u127 127),Z1361,Z1361⟩,⟨Z2418,Z6380,Z2418,Z2418⟩,⟨Z3449,Z7608,Z3449,Z3449⟩⟩,⟨⟨Z764,(R (R (R Z4945 u14 14) u48 48) u78 78),Z764,Z764⟩,⟨(R u1 Z1675 1),(R Z5646 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6614,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3708⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4060 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1044,(R (R Z5052 u14 14) u78 78),Z1044,Z1044⟩,⟨(R u102 Z1903 102),Z5964,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2949 121),Z7016,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4610,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),(R (R Z5333 u48 48) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2198,Z6200,Z2198,Z2198⟩,⟨(R u126 Z3306 126),(R (R Z7358 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4842 u48 48),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5512 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z6448,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3521,Z7674,Z3521,Z3521⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4963 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u42 Z1726 42),(R Z5689 u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2746,(R (R Z6738 u28 28) u92 92),Z2746,Z2746⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4970 u14 14) u78 78) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1744 102),Z5699,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2766,Z6760,Z2766,Z2766⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4071 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1053,Z5193,Z1053,Z1053⟩,⟨Z1923,Z5978,Z1923,Z1923⟩,⟨(R u121 Z2955 121),Z7062,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4632 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),(R Z5344 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2213,(R Z6224 u111 111),Z2213,Z2213⟩,⟨Z3320,(R (R Z7446 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z574,Z4870,Z574,Z574⟩,⟨(R u126 Z1544 126),(R Z5518 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),Z6464,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R (R Z7693 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R (R Z4988 u14 14) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1794,(R (R Z5801 u48 48) u127 127),Z1794,Z1794⟩,⟨Z2826,Z6835,Z2826,Z2826⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4113 u14 14) u78 78),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1104,(R Z5226 u93 93),Z1104,Z1104⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6016,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3021 57),(R (R (R Z7134 u28 28) u92 92) u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4735 u14 14) u78 78),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u57 Z1248 57),(R Z5422 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2246 42),Z6296,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3353,(R (R Z7522 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4891,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5570 u48 48) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2613,Z6518,Z2613,Z2613⟩,⟨Z3596,(R (R Z7742 u28 28) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R (R Z5025 u14 14) u78 78),Z935,Z935⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5831 u45 45) u127 127),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2855,(R (R Z6891 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z320 71),Z4346,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5287 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2074 104),Z6074,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7209,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z515,Z4778,Z515,Z515⟩,⟨Z1322,Z5441,Z1322,Z1322⟩,⟨Z2287,Z6358,Z2287,Z2287⟩,⟨Z3422,(R (R Z7588 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4932 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u92 92),Z5622,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2651,(R (R Z6566 u28 28) u92 92),Z2651,Z2651⟩,⟨Z3647,Z7778,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4028,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R (R Z5041 u14 14) u48 48) u78 78) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u104 Z1862 104),Z5857,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R (R Z6992 u28 28) u92 92),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4492,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z5314,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u42 Z2138 42),Z6146,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 Z3208 126),Z7266,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z546,(R Z4817 u93 93),Z546,Z546⟩,⟨Z1384,(R (R Z5493 u48 48) u127 127),Z1384,Z1384⟩,⟨(R Z2427 u45 45),Z6408,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3488,(R (R Z7633 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z790,(R (R Z4950 u14 14) u78 78),Z790,Z790⟩,⟨(R u65 Z1695 65),(R Z5672 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6632,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4974 u14 14) u78 78) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z5703,Z1767,Z1767⟩,⟨Z2771,Z6789,Z2771,Z2771⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z4094 u14 14) u48 48) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1072,(R Z5207 u127 127),Z1072,Z1072⟩,⟨(R u102 Z1957 102),Z5986,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2959 121),Z7076,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4646 u45 45) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),(R Z5362 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2224,Z6244,Z2224,Z2224⟩,⟨Z3325,Z7455,Z3325,Z3325⟩⟩,⟨⟨Z581,Z4874,Z581,Z581⟩,⟨Z1555,(R (R Z5524 u45 45) u93 93),Z1555,Z1555⟩,⟨(R u121 Z2550 121),Z6480,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z7701,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,(R (R (R Z4994 u14 14) u45 45) u78 78),Z899,Z899⟩,⟨Z1813,Z5809,Z1813,Z1813⟩,⟨Z2830,(R (R Z6842 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4117 u14 14) u78 78) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1114,(R (R Z5234 u93 93) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6028,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),Z7144,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4739 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5427 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2256 42),Z6308,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3372,(R (R Z7527 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4899,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1606,(R Z5577 u93 93),Z1606,Z1606⟩,⟨Z2632,Z6532,Z2632,Z2632⟩,⟨Z3610,(R (R Z7748 u28 28) u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1848,(R (R Z5836 u45 45) u127 127),Z1848,Z1848⟩,⟨(R Z2873 u127 127),(R (R Z6936 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4371 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5295 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6092 u111 111),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u116 Z3105 116),Z7242,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z522,(R Z4783 u127 127),Z522,Z522⟩,⟨(R Z1338 u92 92),Z5451,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2292 u106 106),Z6366,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3428,(R (R Z7593 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4936 u14 14) u78 78) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1658 u92 92),(R Z5628 u45 45),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2659,Z6576,Z2659,Z2659⟩,⟨Z3656,Z7793,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5045 u14 14) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1893 u38 38) u45 45),Z5866,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u104 Z2924 104),(R (R (R Z6998 u28 28) u92 92) u111 111),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z361 71),Z4502,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R Z5320 u48 48),Z1184,Z1184⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6178,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7298,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4826,Z551,Z551⟩,⟨(R Z1390 u92 92),(R Z5498 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6418,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3500,(R (R Z7643 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z803,(R (R Z4954 u14 14) u78 78),Z803,Z803⟩,⟨(R u65 Z1703 65),Z5676,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2713 116),(R Z6664 u111 111),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R (R (R (R Z4978 u14 14) u78 78) u93 93) u127 127),Z859,Z859⟩,⟨Z1773,(R Z5707 u127 127),Z1773,Z1773⟩,⟨(R u126 Z2807 126),Z6811,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4100 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5213,Z1076,Z1076⟩,⟨(R (R u102 Z1975 102) u110 110),Z5994,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2963 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4682,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),(R (R Z5390 u45 45) u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2237 u111 111),Z6260,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3331,(R Z7476 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z590,(R (R Z4882 u45 45) u127 127),Z590,Z590⟩,⟨Z1562,(R (R Z5531 u93 93) u127 127),Z1562,Z1562⟩,⟨Z2570,(R (R Z6496 u28 28) u92 92),Z2570,Z2570⟩,⟨Z3570,Z7714,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),(R (R Z4998 u14 14) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1817,(R Z5816 u127 127),Z1817,Z1817⟩,⟨Z2834,Z6848,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z304 7),Z4236,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R Z5246 u127 127),Z1124,Z1124⟩,⟨(R u104 Z2061 104),Z6046,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z3046 121),(R Z7160 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4745 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1288,Z5431,Z1288,Z1288⟩,⟨(R Z2267 u48 48),Z6318,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3378,Z7535,Z3378,Z3378⟩⟩,⟨⟨Z705,(R (R Z4922 u14 14) u78 78),Z705,Z705⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5585 u93 93) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2638 u52 52),(R (R Z6542 u28 28) u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3616,(R (R Z7755 u28 28) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3974 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5033 u14 14) u45 45) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1852 116),(R Z5844 u48 48),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2877 u127 127),Z6955,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4408 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5303,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),Z6114,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3195 126),(R (R Z7251 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z531,Z4796,Z531,Z531⟩,⟨Z1352,Z5476,Z1352,Z1352⟩,⟨(R (R Z2344 u110 110) u111 111),Z6374,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3443,Z7601,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4940 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1668 1),(R Z5642 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2695 116),Z6600,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3665,Z7839,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4057 u14 14) u78 78),Z141,Z141⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5049 u14 14) u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u102 Z1899 102),(R Z5872 u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2946 57),Z7005,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4596 u48 48),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1202,(R Z5327 u93 93),Z1202,Z1202⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨(R u126 Z3303 126),Z7337,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z559,Z4836,Z559,Z559⟩,⟨Z1461,(R Z5507 u127 127),Z1461,Z1461⟩,⟨(R u57 Z2515 57),Z6434,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3506,(R (R Z7651 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4960 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u42 Z1714 42),(R Z5683 u45 45),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6708 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z881,(R (R (R Z4984 u14 14) u48 48) u78 78),Z881,Z881⟩,⟨Z1790,(R Z5796 u48 48),Z1790,Z1790⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6825,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4104 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5220,Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6004,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7129 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4716,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5409,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u111 111),Z6280,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3339,Z7508,Z3339,Z3339⟩⟩,⟨⟨(R Z597 u92 92),(R Z4887 u48 48),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1584,(R (R Z5561 u45 45) u93 93),Z1584,Z1584⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6504,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3589,(R (R Z7735 u28 28) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R (R (R Z5021 u14 14) u45 45) u78 78),Z910,Z910⟩,⟨Z1827,(R Z5826 u45 45),Z1827,Z1827⟩,⟨Z2839,Z6857,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),(R Z4311 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1128,Z5256,Z1128,Z1128⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z6062 u28 28) u92 92),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u121 Z3059 121),Z7179,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z500,(R (R Z4749 u14 14) u78 78),Z500,Z500⟩,⟨(R (R Z1312 u28 28) u58 58),Z5437,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2277,(R Z6340 u111 111),Z2277,Z2277⟩,⟨Z3385,(R (R Z7568 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4928 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,Z5594,Z1640,Z1640⟩,⟨(R u116 Z2645 116),(R (R Z6554 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3641,(R (R Z7765 u28 28) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R (R (R Z5037 u14 14) u48 48) u78 78),Z958,Z958⟩,⟨(R u104 Z1857 104),(R (R Z5851 u48 48) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6978,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4434,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5309 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6128,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),Z7258,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z541,Z4807,Z541,Z541⟩,⟨(R Z1363 u28 28),(R (R Z5481 u45 45) u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2420,Z6386,Z2420,Z2420⟩,⟨Z3469,Z7612,Z3469,Z3469⟩⟩,⟨⟨Z775,(R (R Z4946 u14 14) u78 78),Z775,Z775⟩,⟨(R u1 Z1677 1),Z5647,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6616,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3712⟩⟩,⟨⟨⟨Z163,(R (R Z4061 u14 14) u78 78),Z163,Z163⟩,⟨Z1046,(R (R (R Z5053 u14 14) u78 78) u127 127),Z1046,Z1046⟩,⟨(R u102 Z1905 102),Z5968,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2951 121),(R (R Z7043 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4614,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1206,(R Z5336 u93 93),Z1206,Z1206⟩,⟨Z2200,Z6204,Z2200,Z2200⟩,⟨(R Z3315 u127 127),(R (R Z7413 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z570 u28 28),Z4845,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5513 u45 45) u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2525 57),Z6452,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3522,(R (R Z7688 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z811,(R (R Z4964 u14 14) u78 78),Z811,Z811⟩,⟨(R u42 Z1727 42),(R Z5691 u48 48),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨Z2751,Z6742,Z2751,Z2751⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z4971 u14 14) u45 45) u78 78) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1757 102),Z5700,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2767,(R (R Z6769 u28 28) u92 92),Z2767,Z2767⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4074 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1056,(R Z5194 u93 93),Z1056,Z1056⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5980,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2956 121),Z7064,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4633 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),(R Z5351 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2217,Z6232,Z2217,Z2217⟩,⟨Z3321,(R (R Z7447 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z576,Z4871,Z576,Z576⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5519 u93 93),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u121 Z2544 121),Z6468,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,(R (R Z7696 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R (R Z4989 u14 14) u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1799,Z5804,Z1799,Z1799⟩,⟨Z2827,(R (R Z6839 u28 28) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4114 u14 14) u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1105,(R Z5230 u93 93),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6018 u111 111),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3022 57),(R (R Z7136 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u42 Z460 42),(R (R Z4736 u14 14) u78 78),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u57 Z1250 57),(R (R Z5423 u45 45) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2250,Z6300,Z2250,Z2250⟩,⟨Z3355,(R (R Z7523 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z4895,(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5571 u48 48) u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2626,Z6520,Z2626,Z2626⟩,⟨Z3606,(R (R Z7744 u28 28) u92 92),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R (R Z5026 u14 14) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5832 u45 45),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2863,(R (R Z6907 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z321 71),Z4350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5288 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2076 104),Z6076,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7217 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z518,Z4779,Z518,Z518⟩,⟨Z1331,Z5445,Z1331,Z1331⟩,⟨(R Z2289 u106 106),Z6360,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3424,(R (R Z7589 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4933 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u92 92),Z5623,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2655,(R (R Z6568 u28 28) u92 92),Z2655,Z2655⟩,⟨Z3649,(R Z7779 u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5042 u14 14) u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5859 u127 127),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u104 Z2920 104),(R (R Z6994 u28 28) u92 92),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z339 7),Z4494,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5315,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6168,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7274,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z547,(R Z4820 u93 93),Z547,Z547⟩,⟨Z1386,Z5494,Z1386,Z1386⟩,⟨(R u104 Z2497 104),(R (R Z6410 u28 28) u92 92),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩,⟨⟨Z791,(R (R (R Z4951 u14 14) u78 78) u127 127),Z791,Z791⟩,⟨(R u65 Z1698 65),(R Z5673 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6644 u111 111),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4975 u14 14) u78 78) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R Z5704 u127 127),Z1768,Z1768⟩,⟨(R u126 Z2800 126),(R (R Z6796 u28 28) u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z189,(R (R (R Z4096 u14 14) u48 48) u78 78),Z189,Z189⟩,⟨(R Z1073 u93 93),(R Z5208 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5988,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u121 Z2960 121),(R Z7079 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4648 u45 45) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,Z5384,Z1223,Z1223⟩,⟨Z2225,Z6248,Z2225,Z2225⟩,⟨Z3326,Z7457,Z3326,Z3326⟩⟩,⟨⟨Z583,(R Z4875 u127 127),Z583,Z583⟩,⟨Z1557,(R Z5527 u93 93),Z1557,Z1557⟩,⟨(R u121 Z2551 121),(R Z6484 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z7704,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R (R (R Z4995 u14 14) u48 48) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1814,(R Z5810 u127 127),Z1814,Z1814⟩,⟨Z2831,(R (R Z6844 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4119 u14 14) u78 78) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1116,Z5235,Z1116,Z1116⟩,⟨(R u71 Z2022 71),Z6036,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z7149 u111 111),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4742 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),(R Z5428 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2257 42),(R (R Z6310 u28 28) u92 92),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3373,(R (R Z7530 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4901,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1614,(R (R Z5580 u93 93) u127 127),Z1614,Z1614⟩,⟨(R Z2634 u52 52),(R (R Z6534 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3613,(R (R Z7750 u28 28) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R (R Z5030 u14 14) u45 45) u78 78),Z943,Z943⟩,⟨(R u104 Z1849 104),(R (R Z5837 u45 45) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2874,(R (R Z6949 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4390 u45 45) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5296 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6100,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R Z3120 u92 92),(R (R Z7248 u28 28) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z523,Z4787,Z523,Z523⟩,⟨Z1339,Z5452,Z1339,Z1339⟩,⟨Z2293,Z6368,Z2293,Z2293⟩,⟨Z3430,(R (R (R Z7594 u28 28) u92 92) u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4937 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R (R Z5631 u45 45) u127 127),Z1659,Z1659⟩,⟨Z2665,Z6580,Z2665,Z2665⟩,⟨Z3658,Z7797,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4046 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5046 u14 14) u78 78) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1894 u38 38),(R Z5868 u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2939 57),(R (R Z7000 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4510 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1191,Z5321,Z1191,Z1191⟩,⟨(R u42 Z2151 42),Z6184,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7301,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z553,Z4829,Z553,Z553⟩,⟨(R Z1391 u92 92),Z5500,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2507,Z6420,Z2507,Z2507⟩,⟨Z3501,(R (R Z7644 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z804,(R (R Z4957 u14 14) u78 78),Z804,Z804⟩,⟨(R u65 Z1704 65),Z5677,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,Z6672,Z2719,Z2719⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R Z4979 u14 14) u78 78),Z864,Z864⟩,⟨Z1782,(R Z5790 u45 45),Z1782,Z1782⟩,⟨(R u126 Z2809 126),Z6812,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4101 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5217,Z1077,Z1077⟩,⟨Z1977,Z5996,Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z7101,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4683,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),(R Z5395 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2238 u111 111),Z6264,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3333,(R (R Z7491 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z593 u92 92),(R Z4884 u48 48),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1566,(R (R Z5551 u45 45) u93 93),Z1566,Z1566⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6498,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3572,Z7729,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R u84 Z906 84),(R (R Z4999 u14 14) u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1818,(R (R Z5821 u45 45) u48 48),Z1818,Z1818⟩,⟨Z2836,Z6849,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),Z4240,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1125,(R Z5251 u48 48),Z1125,Z1125⟩,⟨(R u104 Z2064 104),Z6052,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z3047 121),Z7162,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4746 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1296,Z5434,Z1296,Z1296⟩,⟨Z2273,Z6324,Z2273,Z2273⟩,⟨Z3380,Z7538,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4923 u14 14) u78 78) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5586 u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2640 116),(R (R Z6544 u28 28) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3617,(R (R (R Z7756 u28 28) u92 92) u111 111),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3975 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5034 u14 14) u45 45) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1854 116),(R (R Z5846 u48 48) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2878,(R (R Z6961 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z330 71),(R Z4409 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5304,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z6118,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3197 126),(R (R Z7253 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z535,(R Z4799 u93 93),Z535,Z535⟩,⟨Z1355,Z5478,Z1355,Z1355⟩,⟨(R (R Z2345 u110 110) u111 111),Z6376,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3445,Z7604,Z3445,Z3445⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4943 u14 14) u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u1 Z1672 1),Z5643,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6602,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3666⟩⟩,⟨⟨⟨Z152,(R (R Z4058 u14 14) u78 78),Z152,Z152⟩,⟨Z1023,(R (R (R Z5050 u14 14) u78 78) u127 127),Z1023,Z1023⟩,⟨(R u102 Z1900 102),Z5954,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2947 57),Z7008,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4602,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),(R Z5328 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2194,(R (R Z6194 u28 28) u92 92),Z2194,Z2194⟩,⟨(R u126 Z3304 126),Z7347,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z561,(R Z4837 u127 127),Z561,Z561⟩,⟨Z1464,(R Z5508 u127 127),Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z6436,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,Z7652,Z3517,Z3517⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4961 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1715,(R Z5684 u45 45),Z1715,Z1715⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6721 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z4985 u14 14) u78 78),Z882,Z882⟩,⟨Z1791,(R Z5797 u48 48),Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R (R Z6829 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4105 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5221 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6006,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R (R Z7130 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z436,Z4724,Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5411 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z6284 u111 111),Z2242,Z2242⟩,⟨Z3341,(R (R Z7512 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4888 u48 48) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1585,(R (R Z5562 u45 45) u93 93),Z1585,Z1585⟩,⟨(R u116 Z2589 116),Z6506,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3591,(R (R Z7737 u28 28) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,(R (R (R Z5022 u14 14) u48 48) u78 78),Z915,Z915⟩,⟨Z1833,(R (R Z5827 u45 45) u127 127),Z1833,Z1833⟩,⟨Z2840,Z6863,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z317 7),Z4319,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z5257 u127 127),Z1129,Z1129⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z6064 u28 28) u92 92),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u121 Z3060 121),Z7182,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z503,(R (R (R Z4750 u14 14) u78 78) u127 127),Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5438,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2278,Z6348,Z2278,Z2278⟩,⟨Z3386,Z7572,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4929 u14 14) u45 45) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R Z5597 u127 127),Z1642,Z1642⟩,⟨(R u116 Z2646 116),(R (R Z6556 u28 28) u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3642,Z7769,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R (R (R Z5038 u14 14) u48 48) u78 78),Z969,Z969⟩,⟨(R u116 Z1858 116),(R (R Z5852 u48 48) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R (R Z6982 u28 28) u92 92),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨Z334,Z4452,Z334,Z334⟩,⟨(R u71 Z1169 71),Z5310,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R (R Z6130 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z7259,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z543,Z4810,Z543,Z543⟩,⟨(R Z1364 u28 28),(R (R Z5487 u45 45) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6392 u111 111),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3470,Z7614,Z3470,Z3470⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4947 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1689 65),(R Z5649 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6620 u111 111),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3713⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4062 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1047,(R (R Z5054 u14 14) u78 78),Z1047,Z1047⟩,⟨Z1909,Z5972,Z1909,Z1909⟩,⟨(R u121 Z2952 121),Z7045,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4618 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1207 u20 20),(R Z5337 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,Z6208,Z2207,Z2207⟩,⟨Z3317,Z7417,Z3317,Z3317⟩⟩,⟨⟨(R Z571 u28 28),Z4847,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5515 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R (R Z6454 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R (R Z7689 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4965 u14 14) u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u42 Z1732 42),(R (R Z5692 u48 48) u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2757,(R Z6745 u111 111),Z2757,Z2757⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3803,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z4972 u14 14) u48 48) u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R Z5701 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2769,Z6773,Z2769,Z2769⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R Z4090 u14 14) u45 45) u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1062,Z5196,Z1062,Z1062⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5982,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u121 Z2957 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4634 u45 45),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1219 84),Z5354,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2219,Z6236,Z2219,Z2219⟩,⟨Z3322,(R (R Z7449 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z577,Z4872,Z577,Z577⟩,⟨Z1553,(R (R Z5520 u93 93) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6472,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,Z7697,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R (R (R Z4990 u14 14) u78 78) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1802,(R Z5806 u127 127),Z1802,Z1802⟩,⟨Z2828,(R (R Z6840 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4115 u14 14) u78 78),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1108,(R Z5231 u93 93),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6020 u111 111),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3029 57),Z7139,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z469,(R (R (R Z4737 u14 14) u78 78) u93 93),Z469,Z469⟩,⟨(R u57 Z1251 57),(R Z5425 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2251,Z6304,Z2251,Z2251⟩,⟨Z3357,(R (R Z7524 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z625 u45 45),Z4896,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1604 u127 127),(R Z5573 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2629,(R Z6524 u111 111),Z2629,Z2629⟩,⟨Z3608,(R (R (R Z7745 u28 28) u92 92) u111 111),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R (R Z5027 u14 14) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1845 104),(R Z5833 u45 45),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2864,Z6911,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z322 71),Z4359,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5291 u45 45) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2081 104),Z6080,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7228 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z519,Z4781,Z519,Z519⟩,⟨(R Z1336 u92 92),Z5449,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2290 u106 106),(R (R Z6362 u28 28) u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3425,(R (R Z7590 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4934 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1656,(R Z5624 u127 127),Z1656,Z1656⟩,⟨Z2656,Z6570,Z2656,Z2656⟩,⟨Z3651,Z7781,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5043 u14 14) u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1864 116),(R Z5861 u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u104 Z2921 104) 116),(R (R Z6995 u28 28) u92 92),(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4498,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,Z5318,Z1177,Z1177⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6172,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3231,(R Z7275 u111 111),Z3231,Z3231⟩⟩,⟨⟨Z548,(R Z4824 u93 93),Z548,Z548⟩,⟨(R Z1388 u92 92),Z5495,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u104 Z2498 104),(R (R Z6412 u28 28) u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3496,Z7637,Z3496,Z3496⟩⟩,⟨⟨Z794,(R (R (R Z4952 u14 14) u78 78) u93 93),Z794,Z794⟩,⟨(R u65 Z1700 65),Z5674,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6652,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4976 u14 14) u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z5705,Z1770,Z1770⟩,⟨(R u126 Z2803 126),(R (R Z6808 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4097 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u93 93),Z5209,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5990 u28 28) u92 92),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z2961 121),(R (R Z7085 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4654 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z5387,Z1224,Z1224⟩,⟨Z2230,Z6252,Z2230,Z2230⟩,⟨Z3327,Z7464,Z3327,Z3327⟩⟩,⟨⟨Z585,(R (R Z4876 u45 45) u48 48),Z585,Z585⟩,⟨Z1559,(R Z5529 u93 93),Z1559,Z1559⟩,⟨Z2556,Z6492,Z2556,Z2556⟩,⟨Z3566,Z7705,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R (R Z4996 u14 14) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1815,Z5812,Z1815,Z1815⟩,⟨Z2832,(R (R (R Z6845 u28 28) u92 92) u111 111),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4120 u14 14) u78 78) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1119,Z5242,Z1119,Z1119⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6040,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u57 Z3033 57),Z7154,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R (R Z4743 u14 14) u45 45) u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u121 Z1276 121),(R Z5429 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2258 42),(R (R Z6312 u28 28) u92 92),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3375,Z7531,Z3375,Z3375⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4903 u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5581 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R (R Z6536 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3614,(R (R (R Z7751 u28 28) u92 92) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z944 84),(R (R (R Z5031 u14 14) u45 45) u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R Z5842 u48 48) u127 127),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R Z2875 u127 127),Z6950,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4392 u45 45) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z5299,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6104,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7249 u28 28) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z525,Z4790,Z525,Z525⟩,⟨(R Z1340 u92 92),(R Z5453 u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2294 u106 106),Z6370,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3437,(R (R Z7596 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4938 u14 14) u78 78) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5637 u48 48) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2693 116),Z6588,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3661,Z7799,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4055 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5047 u14 14) u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1895 u38 38) u45 45),Z5869,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u57 Z2941 57),Z7001,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4590 u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,Z5324,Z1197,Z1197⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6188,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3301 126),(R (R Z7322 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z555,Z4832,Z555,Z555⟩,⟨(R Z1392 u92 92),(R Z5502 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2509 57),Z6424,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,(R (R Z7646 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z4958 u14 14) u45 45) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1706,Z5678,Z1706,Z1706⟩,⟨Z2735,Z6698,Z2735,Z2735⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,(R (R Z4982 u14 14) u78 78),Z869,Z869⟩,⟨Z1787,(R Z5792 u45 45),Z1787,Z1787⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6814,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4102 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5218,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5998,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7118 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4690 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,(R Z5401 u48 48),Z1232,Z1232⟩,⟨Z2239,Z6268,Z2239,Z2239⟩,⟨Z3335,Z7495,Z3335,Z3335⟩⟩,⟨⟨(R Z595 u92 92),(R Z4885 u48 48),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1574,(R (R Z5558 u93 93) u127 127),Z1574,Z1574⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6500,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3575,(R (R Z7733 u28 28) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R (R Z5000 u14 14) u78 78),Z908,Z908⟩,⟨Z1820,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1820,Z1820⟩,⟨Z2837,Z6852,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z306 7),Z4248,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,Z5253,Z1126,Z1126⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6056,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u121 Z3048 121),(R Z7167 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R (R Z4747 u14 14) u78 78),Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5435 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2274,Z6328,Z2274,Z2274⟩,⟨Z3382,Z7540,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4924 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1634,Z5589,Z1634,Z1634⟩,⟨(R u116 Z2642 116),(R (R Z6546 u28 28) u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3619,(R (R Z7758 u28 28) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3976 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R (R (R (R Z5035 u14 14) u45 45) u78 78) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1855 104),(R Z5847 u48 48),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6965,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4416 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5306 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z6120,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3199 126),(R (R (R Z7254 u28 28) u92 92) u111 111),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z538,Z4800,Z538,Z538⟩,⟨Z1358,Z5479,Z1358,Z1358⟩,⟨(R Z2347 u111 111),Z6378,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3446,Z7605,Z3446,Z3446⟩⟩,⟨⟨Z758,(R (R (R Z4944 u14 14) u45 45) u78 78),Z758,Z758⟩,⟨(R u1 Z1674 1),Z5644,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2697 116),Z6608,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3670⟩⟩,⟨⟨⟨Z159,(R (R Z4059 u14 14) u78 78),Z159,Z159⟩,⟨Z1032,(R (R Z5051 u14 14) u78 78),Z1032,Z1032⟩,⟨(R u102 Z1902 102),Z5956,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7010,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4604,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1204 u20 20),(R Z5331 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2196,(R (R Z6196 u28 28) u92 92),Z2196,Z2196⟩,⟨(R u126 Z3305 126),(R (R Z7356 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z564,Z4840,Z564,Z564⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5509 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),(R Z6440 u111 111),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,Z7659,Z3519,Z3519⟩⟩,⟨⟨Z809,(R (R Z4962 u14 14) u78 78),Z809,Z809⟩,⟨(R u42 Z1720 42),(R (R Z5686 u45 45) u127 127),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6725,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R (R Z4986 u14 14) u78 78),Z884,Z884⟩,⟨Z1792,(R Z5798 u48 48),Z1792,Z1792⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6831,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z247,(R (R Z4111 u14 14) u78 78),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5222 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6008,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R (R Z7131 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z440,(R Z4732 u127 127),Z440,Z440⟩,⟨(R u57 Z1244 57),(R Z5416 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2244 42),Z6292,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3351,Z7513,Z3351,Z3351⟩⟩,⟨⟨Z599,Z4889,Z599,Z599⟩,⟨(R Z1600 u93 93),(R (R (R Z5565 u45 45) u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2602 116),Z6508,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3593,(R (R Z7740 u28 28) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R (R Z5023 u14 14) u78 78),Z917,Z917⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5828 u45 45),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2848,(R Z6878 u111 111),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),Z4322,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5283,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6068,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z3069 u127 127),(R (R Z7192 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z512,Z4772,Z512,Z512⟩,⟨Z1319,Z5439,Z1319,Z1319⟩,⟨Z2285,Z6352,Z2285,Z2285⟩,⟨Z3388,(R (R Z7578 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4930 u14 14) u48 48) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,Z5619,Z1646,Z1646⟩,⟨(R u116 Z2647 116),(R (R (R Z6558 u28 28) u92 92) u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3644,Z7772,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,Z4014,Z87,Z87⟩,⟨(R u84 Z997 84),(R (R (R Z5039 u14 14) u48 48) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1860 116),Z5854,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2911 116),Z6983,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4467 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5312 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u106 106),(R (R Z6132 u28 28) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3204 126),Z7261,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z544,(R Z4812 u127 127),Z544,Z544⟩,⟨(R Z1365 u28 28),(R Z5488 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6400,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3471,Z7619,Z3471,Z3471⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4948 u14 14) u78 78),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1692 65),(R Z5651 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6626,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3716⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4067 u14 14) u78 78) u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1049,(R (R (R Z5055 u14 14) u78 78) u127 127),Z1049,Z1049⟩,⟨Z1911,Z5974,Z1911,Z1911⟩,⟨(R u121 Z2953 121),Z7049,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R (R Z4622 u45 45) u48 48),Z387,Z387⟩,⟨(R u84 Z1209 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨Z3318,(R (R Z7444 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z572 u28 28),(R Z4848 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u126 Z1539 126),(R Z5516 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2538 121),(R (R Z6456 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R (R Z7690 u28 28) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4966 u14 14) u78 78) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u38 38),Z5696,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2758,(R (R Z6754 u28 28) u92 92),Z2758,Z2758⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35093 ok35093)
