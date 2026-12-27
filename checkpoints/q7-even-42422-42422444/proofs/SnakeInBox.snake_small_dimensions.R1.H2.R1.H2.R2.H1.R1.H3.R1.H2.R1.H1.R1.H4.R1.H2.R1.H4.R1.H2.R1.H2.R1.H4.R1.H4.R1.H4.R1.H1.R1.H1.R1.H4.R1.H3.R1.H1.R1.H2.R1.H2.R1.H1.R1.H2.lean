import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 737291) (lf 57349) (lf 57349)) (node (lf 11476967587) (lf 8855464076158700388406) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 137997836943368) (lf 14295801989) (lf 14295801989)) (node (lf 141303419363505) (lf 5903624713299868942348) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13758472325) (lf 8855392002071987912728) (lf 13758472325) (lf 13758472325)) (node (lf 58827026571307) (lf 14227947604) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712209) (lf 138001058545686) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 936849887629803542) (lf 2105595) (lf 2105595))) (node (node (lf 10268876947) (lf 7896161321232462676012) (lf 10268876947) (lf 10268876947)) (node (lf 1369155862660497424) (lf 8486466160781729382484) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526426865689) (lf 1130514568150859812) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 936856486981271620) (lf 3195173) (lf 3195173))) (node (node (lf 828750302635262088) (lf 9150548929844295155764) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 1080990361923141722) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820014244) (lf 1103489673596534846) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375461))) (node (node (node (lf 1597603) (lf 1080989262411497483) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 125356808634426) (lf 15369281699) (lf 15369281699)) (node (lf 1613961) (lf 134702523580428) (lf 1613961) (lf 1613961)) (node (lf 2023669) (lf 7453277316283856453644) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 8855446045267516456984) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 16107044954) (lf 3288703019) (lf 3288703019)) (node (lf 132506252353741) (lf 1130496975293464602) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162371) (lf 101165808025632) (lf 3162371) (lf 3162371))) (node (node (lf 7822230218758660702340) (lf 9150611975841031946284) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 8486529211176512684116) (lf 12148170915) (lf 12148170915)) (node (lf 6510272591) (lf 1103492970520854566) (lf 6510272591) (lf 6510272591)) (node (lf 3309873) (lf 936853182003937342) (lf 3309873) (lf 3309873))) (node (node (lf 14832328845) (lf 1026919679543509044) (lf 14832328845) (lf 14832328845)) (node (lf 1126002723126591642) (lf 1035953265735155812) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1621357445551800420) (lf 1130534361507938372) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3506539))) (node (node (node (lf 13221568645) (lf 8264952076524132401176) (lf 13221568645) (lf 13221568645)) (node (lf 56628540137507) (lf 963872580879171642) (lf 56628540137507) (lf 56628540137507)) (node (lf 13826089154) (lf 1103473178103300116) (lf 13826089154) (lf 13826089154)) (node (lf 2040053) (lf 720657311219318804) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 98967589650476) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 136354877866086) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1130493677161185312) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 828755801064947750) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145171) (lf 102266661453876) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 1035945568885227606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1585320401054597152) (lf 134701583630378) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342661)) (node (node (lf 253979) (lf 116560447045686) (lf 253979) (lf 253979)) (node (lf 860289795624386718) (lf 1117024657037197418) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1080994217999302828) (lf 5460866824533992112136) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3375481))) (node (node (node (lf 1188963496839159814) (lf 10201415704) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416508069) (lf 1080966173606936634) (lf 12416508069) (lf 12416508069)) (node (lf 8707854109071898132620) (lf 134700107366420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712130775) (lf 936830093333495828) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 8855274919476792344620) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1008918473831350348) (lf 11879702695) (lf 11879702695)) (node (lf 9003002017000365523092) (lf 134700912541728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 909820589123387434) (lf 3211543) (lf 3211543))) (node (node (lf 48929945329673) (lf 918833286070501428) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 1035945570495938646) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504023779) (lf 134701986283568) (lf 15504023779) (lf 15504023779)) (lf 3359063)) (node (node (lf 1297089471455674384) (lf 8855392018564662329398) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15235375299) (lf 1103475376321282056) (lf 15235375299) (lf 15235375299)) (node (lf 131957436235950) (lf 6051252706886319079432) (lf 131957436235950) (lf 131957436235950)) (lf 11543085063)))) (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 8855473083357955145782) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 1130484879725854732) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153054011731837136) (lf 6493920523659648335884) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 139271) (lf 8265105198911463276568) (lf 139271) (lf 139271)) (node (lf 90068884478223274941366282) (lf 14362034262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 1130514567211335702) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2105581) (lf 855766398478565398) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 954857687458938924) (lf 14295408787) (lf 14295408787)) (node (lf 16174686383) (lf 963886876946251860) (lf 16174686383) (lf 16174686383)) (node (lf 12691900407449987481624) (lf 137999715991588) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3211559) (lf 111063023157322) (lf 3211559) (lf 3211559))) (node (node (lf 10404368998033136959498) (lf 1035926877187555380) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228341803) (lf 8456585306) (lf 4228341803) (lf 4228341803)) (node (lf 108203214782563847118798886) (lf 1130517868430622782) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506533))) (node (node (node (lf 1409359877) (lf 1117024657037197319) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 136351925076026) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1103496267310956556) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 909804096448970764) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 1026904285038542872) (lf 1695919) (lf 1695919)) (node (lf 3020251149) (lf 126458870415456) (lf 3020251149) (lf 3020251149)) (node (lf 15101206673) (lf 138001058578458) (lf 15101206673) (lf 15101206673)) (node (lf 3252619) (lf 909815091565248544) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 1035922480751755308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 1035944469642133588) (lf 12282388627) (lf 12282388627)) (node (lf 8523571287) (lf 134701315194918) (lf 8523571287) (lf 8523571287)) (node (lf 3506485) (lf 909834882774548548) (lf 3506485) (lf 3506485))) (node (node (lf 87971266199692) (lf 1035926878798266420) (lf 87971266199692) (lf 87971266199692)) (node (lf 434221) (lf 1080989262411546724) (lf 434221) (lf 434221)) (node (lf 61030076801067) (lf 134703731245130) (lf 61030076801067) (lf 61030076801067)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 9150395792063801491480) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 1026922976333479994) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 1103478675661520916) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 7674611227969055965204) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 8855247897879028072492) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 1032298) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1130496975696117792) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 963870386017198226) (lf 9150422829054728552500) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 34638307680295) (lf 117656200626262) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709823778976) (lf 1103512761998884906) (lf 123709823778976) (lf 123709823778976)) (lf 3457357)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (node (lf 105015575691422) (lf 1130480481410842632) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129856929871) (lf 7010429355525432049672) (lf 62129856929871) (lf 62129856929871)) (lf 3473785))) (node (node (node (lf 106507) (lf 7822338305145354944536) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 123158993305676) (lf 12416508041) (lf 12416508041)) (node (lf 5436465227) (lf 1130488178931875862) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 828750302432985110) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 117659287601196) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 9150611993433217990732) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788950) (lf 1103512761327796256) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326231) (lf 1071957878195994672) (lf 3326231) (lf 3326231))) (node (node (lf 84122774184073) (lf 918833288486420532) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 1117010363788755030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 1130534360165761072) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 123705863954585) (lf 8412679167994082541622) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940561512599404548) (lf 134702523547656) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407076245678) (lf 720650713075810312) (lf 131407076245678) (lf 131407076245678)) (lf 1080958476085461003)))) (node (node (node (node (lf 548883) (lf 16643981319) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 9150666024534118629430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1892547) (lf 1103472078054785036) (lf 1892547) (lf 1892547)) (node (lf 1153054011731607728) (lf 7453151215494289850380) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 253963) (lf 8855401009271242670104) (lf 253963) (lf 253963)) (node (lf 102816082649251) (lf 14362165334) (lf 102816082649251) (lf 102816082649251)) (node (lf 123709085573325) (lf 137998776336406) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941725) (lf 1071939182069088278) (lf 1941725) (lf 1941725))) (node (node (lf 14295441557) (lf 8855401020266358947884) (lf 14295441557) (lf 14295441557)) (node (lf 16174686353) (lf 1080980466318393428) (lf 16174686353) (lf 16174686353)) (node (lf 15101305045) (lf 1130496976098770982) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 1071971072872398928) (lf 3326247) (lf 3326247))) (node (node (lf 12550660251) (lf 98964502954036) (lf 12550660251) (lf 12550660251)) (node (lf 34638576050203) (lf 8855464099248444571744) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577847527) (lf 138001460822078) (lf 16577847527) (lf 16577847527)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 774702704831594520) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 918836585679126586) (lf 15369412773) (lf 15369412773)) (node (lf 58829979607107) (lf 1130534357749841932) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 7010438369321756573716) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 8855473066865280729112) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 15033417824) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1130514567479771162) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 828753601907441700) (lf 3482023) (lf 3482023))) (node (node (lf 87421443301523) (lf 9150666019036560490540) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482805) (lf 1080980466318524500) (lf 1482805) (lf 1482805)) (node (lf 12913288357932333383710) (lf 1130534359494672422) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3244351) (lf 111057654448202) (lf 3244351) (lf 3244351))) (node (node (lf 120957017686156) (lf 9150666023434607001652) (lf 120957017686156) (lf 120957017686156)) (node (lf 69823216672815) (lf 1080989263351119972) (lf 69823216672815) (lf 69823216672815)) (node (lf 1630363545428901930) (lf 134704133898320) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457393))) (node (node (node (lf 73735) (lf 837753102030815256) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 8486511182484352008250) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082885) (lf 1103486372243030036) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 101165002588180) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 819749696221659180) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 7896161338824648720460) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 138001058627616) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 12080332852) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 9150593984532266614870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1153045214430625952) (lf 1103486374122078256) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3244369)) (node (node (lf 12819095707) (lf 136351656640566) (lf 12819095707) (lf 12819095707)) (node (lf 1614019) (lf 1130485978969063432) (lf 1614019) (lf 1614019)) (node (lf 61030076833871) (lf 5903633718300100444168) (lf 61030076833871) (lf 61030076833871)) (lf 3219847))) (node (node (node (lf 9887652990688889487364) (lf 918817893981454360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589961) (lf 131955086458956) (lf 12416589961) (lf 12416589961)) (node (lf 7449731147) (lf 1130493676490096662) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 720658410730946582) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161240211) (lf 126455380754476) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1035940072937799756) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 1130496975964553252) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 96764003287088) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462601) (lf 8486457135990288580660) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 1117015860944044122) (lf 12416639157) (lf 12416639157)) (node (lf 1603338648727339076) (lf 138002266783818) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490139)) (node (node (lf 123705863905425) (lf 963870384271835190) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295802051) (lf 1103489669972656136) (lf 14295802051) (lf 14295802051)) (node (lf 62129856716849) (lf 828753600028393480) (lf 62129856716849) (lf 62129856716849)) (lf 12214255627)))) (node (node (node (node (lf 1335429) (lf 1026937269984591883) (lf 1335429) (lf 1335429)) (node (lf 10773348927599370608674) (lf 116560715481146) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15503909059) (lf 1103475376589717516) (lf 15503909059) (lf 15503909059)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 1026904284635807768) (lf 647199) (lf 647199)) (node (lf 102266125508770) (lf 15033172058) (lf 102266125508770) (lf 102266125508770)) (node (lf 132506252353743) (lf 1130534358420930582) (lf 132506252353743) (lf 132506252353743)) (node (lf 17249018097) (lf 101165405241370) (lf 17249018097) (lf 17249018097))) (node (node (lf 12147925125) (lf 1080958476085837868) (lf 12147925125) (lf 12147925125)) (node (lf 3959857203) (lf 8486511196778003169364) (lf 3959857203) (lf 3959857203)) (node (lf 1810645) (lf 138001058676774) (lf 1810645) (lf 1810645)) (node (lf 3260715) (lf 882809986475393086) (lf 3260715) (lf 3260715))) (node (node (lf 10805797013) (lf 1008905281033994292) (lf 10805797013) (lf 10805797013)) (node (lf 102816351084699) (lf 1035951068054077536) (lf 102816351084699) (lf 102816351084699)) (node (lf 62129454243941) (lf 1103496271069052996) (lf 62129454243941) (lf 62129454243941)) (lf 3359083))) (node (node (node (lf 4630814725) (lf 774702707247513624) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 954865382698156090) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389532354) (lf 1103469879568367636) (lf 113263389532354) (lf 113263389532354)) (node (lf 1859795) (lf 7674539170375017906196) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 1116976278525526040) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 136354743648356) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 134700510019610) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 1071957877390688292) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 8412535051706494795828) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740197) (lf 1080980467258097748) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288977) (lf 138001058709546) (lf 6510288977) (lf 6510288977)) (node (lf 3178821) (lf 130849266532440) (lf 3178821) (lf 3178821))) (node (node (lf 4228128799) (lf 837769592289312822) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 126452293779558) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 16175177901) (lf 134706147213400) (lf 16175177901) (lf 16175177901)) (lf 3424627))) (node (node (node (lf 9739988966106397196292) (lf 10201284632) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 9150611983537613340730) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 1130514567077117972) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 882786897804951572) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 8265105227498765598796) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1103492970118201376) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 7453277332776530870314) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 12080463924) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 8855464093750886432854) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 1103492971191943216) (lf 7181492323) (lf 7181492323)) (lf 3391829)) (node (node (lf 53328528793625) (lf 918834386655871030) (lf 53328528793625) (lf 53328528793625)) (node (lf 1663171) (lf 1103472077786349576) (lf 1663171) (lf 1663171)) (node (lf 110621361574202983892762670) (lf 7674521149379438624776) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3408255))) (node (node (node (lf 9887797121270128132100) (lf 8265096191712208519192) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101166211170440) (lf 14227816532) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040730831) (lf 1130496975025029142) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315284664) (lf 828753600967917590) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801122323) (lf 11543756844) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369121227842879504) (lf 1117004866230616140) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287348761) (lf 138001058660388) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244321) (lf 104465953390654) (lf 3244321) (lf 3244321))) (node (node (lf 720660063086346376) (lf 963869282344288308) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622839) (lf 1080989262411497562) (lf 16711622839) (lf 16711622839)) (node (lf 1099008066820260036) (lf 16443179112) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3318163)) (node (node (lf 2885984291) (lf 8412724203990356328502) (lf 2885984291) (lf 2885984291)) (node (lf 14295867589) (lf 1130517864806744072) (lf 14295867589) (lf 14295867589)) (node (lf 1657386792661942320) (lf 74773770731528) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 13690830859))))) (node (node (node (node (node (lf 90117) (lf 15033171979) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 9150611981338590085174) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 1103512759717183496) (lf 15369543813) (lf 15369543813)) (node (lf 132507191877809) (lf 6051198665889813790732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13758734477) (lf 9150539907251877609496) (lf 13758734477) (lf 13758734477)) (node (lf 58827831877675) (lf 131955623329876) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 1103486372377247766) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 101165136805910) (lf 2056429) (lf 2056429))) (node (node (lf 99516071190675) (lf 8265096202707324796972) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369155862660481040) (lf 963886875604074580) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 66526963769369) (lf 1103496268921569316) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 107764488405060) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 963869284760207412) (lf 1269787) (lf 1269787)) (node (lf 1116994424628740248) (lf 126452293746778) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892455) (lf 1130511271360757822) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 106663500726404) (lf 125352782102539) (lf 106663500726404) (lf 106663500726404)) (node (lf 99517413499043) (lf 126456320278586) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712265) (lf 138001058463756) (lf 1712265) (lf 1712265)) (node (lf 2056437) (lf 936849886958714892) (lf 2056437) (lf 2056437))) (node (node (lf 1695889) (lf 9150593950447406153752) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 16643981402) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 1103478676064174106) (lf 123709085556881) (lf 123709085556881)) (node (lf 3187075) (lf 1071957877122252832) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 1035922479409578028) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 8855464092651374805076) (lf 12148170899) (lf 12148170899)) (node (lf 8523620439) (lf 1130514568285077542) (lf 8523620439) (lf 8523620439)) (node (lf 3326257) (lf 104460584681534) (lf 3326257) (lf 3326257))) (node (node (lf 10805747853) (lf 1035926877456089140) (lf 10805747853) (lf 10805747853)) (node (lf 9224227823600260169882) (lf 8855473108646722584676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1621361843598311524) (lf 1130517869235929162) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 8412526029114077249560) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 8412679170193105797178) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 7674584206371291693076) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 7822230229749414133804) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 15436071014) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 1103473178908606496) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 828759099599880230) (lf 3326217) (lf 3326217))) (node (node (lf 118209782210711) (lf 8412553066105004310580) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098977826827436180) (lf 117654858448982) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709890896033) (lf 138000118513706) (lf 123709890896033) (lf 123709890896033)) (lf 3195211)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (node (lf 105015844192430) (lf 136347898544234) (lf 105015844192430) (lf 105015844192430)) (node (lf 1957999) (lf 5534689829625983565832) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 1122437) (lf 131951596797976) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 116561923440716) (lf 11208532105) (lf 11208532105)) (node (lf 8707854107422429315212) (lf 137998642249748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130743) (lf 8781587009179482718228) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 837764097147093036) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 9150593979034708475980) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653250196) (lf 137999447425056) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227927) (lf 93465468403754) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233353) (lf 8486421107193269551156) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 1117010363385987158) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 134701986414640) (lf 15369789635) (lf 15369789635)) (lf 3408215)) (node (node (lf 10625756950164884619280) (lf 9150539923744552026166) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 1130496974085505032) (lf 1613893) (lf 1613893)) (node (lf 1080995317645164718) (lf 828750301493461000) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 11543085067)))) (node (node (node (node (lf 155659) (lf 868359) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1035927978309894198) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 1130485979237498892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153054011731837104) (lf 828743704692031500) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 253969) (lf 8412679151501408124952) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 123159664394326) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078771728) (lf 1103496267982045206) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2105565) (lf 909809594007109654) (lf 2105565) (lf 2105565))) (node (node (lf 117110136283283) (lf 963864884297777196) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686289) (lf 1008922871206723668) (lf 11879686289) (lf 11879686289)) (node (lf 6107586635) (lf 1103512761596231716) (lf 6107586635) (lf 6107586635)) (node (lf 3227943) (lf 111063023288394) (lf 3227943) (lf 3227943))) (node (node (lf 10404369013426501148682) (lf 98963160776756) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341787) (lf 1117024657037197402) (lf 4228341787) (lf 4228341787)) (node (lf 13208400238713586335782) (lf 134702925807678) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 12483280954) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 1130517865075179532) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 76972793987084) (lf 2056439) (lf 2056439))) (node (node (lf 113261375897744) (lf 8855464059666025971736) (lf 113261375897744) (lf 113261375897744)) (node (lf 3288703013) (lf 15033253984) (lf 3288703013) (lf 3288703013)) (node (lf 16174948497) (lf 1130507970409906202) (lf 16174948497) (lf 16174948497)) (node (lf 3285391) (lf 936836690403262496) (lf 3285391) (lf 3285391))) (node (node (lf 84023517438318590189256710) (lf 1080958476085968940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 8855473099850629562452) (lf 12550824099) (lf 12550824099)) (node (lf 8523571279) (lf 134701315325990) (lf 8523571279) (lf 8523571279)) (node (lf 3359031) (lf 107759119564868) (lf 3359031) (lf 3359031))) (node (node (lf 120957017735316) (lf 1080962874132480052) (lf 120957017735316) (lf 120957017735316)) (node (lf 1564735) (lf 1117018059967381604) (lf 1564735) (lf 1564735)) (node (lf 61030076604459) (lf 138002266128458) (lf 61030076604459) (lf 61030076604459)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 100065759117336) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 102261695660090) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388872717) (lf 1130500273425743892) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 7674638249566820237332) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 810742499382820908) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 136355548954736) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369477) (lf 1103478676466827296) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260685) (lf 936849888703545382) (lf 3260685) (lf 3260685))) (node (node (lf 963870386419859607) (lf 112162266251316) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 30239992635415) (lf 8412724221582542372950) (lf 30239992635415) (lf 30239992635415)) (node (lf 140752589652128) (lf 1130534359763107882) (lf 140752589652128) (lf 140752589652128)) (lf 3490125)) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 1103463281693196296) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 62129856929839) (lf 7674512142180183867400) (lf 62129856929839) (lf 62129856929839)) (lf 3506553))) (node (node (node (lf 221195) (lf 8265060162915189489688) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 125358016593996) (lf 12416589989) (lf 12416589989)) (node (lf 663631) (lf 1103469879702585366) (lf 663631) (lf 663631)) (node (lf 2039929) (lf 7010483406417541988374) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 11543461932) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 1035940071595622476) (lf 16040452267) (lf 16040452267)) (node (lf 14430134423) (lf 1130534359092019232) (lf 14430134423) (lf 14430134423)) (node (lf 3490073) (lf 855780692129726512) (lf 3490073) (lf 3490073))) (node (node (lf 101715094462613) (lf 7896161325630509187124) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 1026943867054456922) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 134702926594110) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 10805780625) (lf 8486466144289054965814) (lf 10805780625) (lf 10805780625)) (node (lf 11953940565910645915652) (lf 138001058430984) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1974385) (lf 720650714149552136) (lf 1974385) (lf 1974385)) (lf 12080021511)))) (node (node (node (node (lf 548899) (lf 16643981323) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1080963974583681078) (lf 1351717) (lf 1351717)) (node (lf 1761487) (lf 1130493675819008012) (lf 1761487) (lf 1761487)) (node (lf 1153054011597390000) (lf 7674512144379207122956) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 385035) (lf 9150548914451132366872) (lf 385035) (lf 385035)) (node (lf 837765199746654370) (lf 131955757547606) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 132505178595533) (lf 134700241584150) (lf 132505178595533) (lf 132505178595533)) (node (lf 1153058959936815324) (lf 828753601236353050) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 99516071190661) (lf 9150548925446248644652) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080961229026328720) (lf 1117009263874228308) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101305037) (lf 1103478676869480486) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 12348883032) (lf 3162411) (lf 3162411))) (node (node (lf 12550627475) (lf 8412724202890844700724) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 9150612004428334268512) (lf 105015911276715) (lf 105015911276715)) (node (lf 16040911015) (lf 1103512763341062206) (lf 16040911015) (lf 16040911015)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 8264916047727113371672) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 8265096210403906191418) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 1103464382010146836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 7674521155976508391444) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 9150620972045170425880) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577771) (lf 126459138850916) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 1130517866014703642) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 855785095276511268) (lf 3514795) (lf 3514795))) (node (node (lf 100615582834835) (lf 1080958477025542188) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187621) (lf 1117009263874359380) (lf 3557187621) (lf 3557187621)) (node (lf 12913288357932064948254) (lf 1103478677137915946) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3277119) (lf 1071967769371279434) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 1080962875072053300) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 1117018060370149476) (lf 69823216672799) (lf 69823216672799)) (node (lf 1630361895557480490) (lf 1103512764549021776) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3482023))) (node (node (node (lf 188423) (lf 112160387203096) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 1008908578226700346) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 1130507970007253012) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 7674701299961603538964) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 8855256905078282829868) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 8265096220299510841420) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 1103486373048336416) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211535) (lf 855775194571587622) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 123157382692916) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 1008923972731666518) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 1130507971886301232) (lf 1859683) (lf 1859683)) (lf 3293521)) (node (node (lf 12819095703) (lf 12214845494) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1130488177992351752) (lf 13624713411) (lf 13624713411)) (node (lf 61030076833839) (lf 6051207670890045292552) (lf 61030076833839) (lf 61030076833839)) (lf 3416479))) (node (node (node (lf 9887797105876965343236) (lf 8855355973274968883224) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 828759099600830600) (lf 136353133035596) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 909391) (lf 1103473178237517846) (lf 909391) (lf 909391)) (node (lf 206716307046488) (lf 8781370837496880168982) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7748434236364146507923) (lf 11543593004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 112158642618444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882133) (lf 1103478676735262756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 1071953475720118320) (lf 3293467) (lf 3293467))) (node (node (lf 101715631349909) (lf 8855392017465150701620) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 123153758814298) (lf 101717107974297) (lf 101717107974297)) (node (lf 1603338648727339044) (lf 134704134553680) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211615)) (node (node (lf 1008894837821472912) (lf 1008906378532306998) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369543875) (lf 1103492968507588616) (lf 15369543875) (lf 15369543875)) (node (lf 62129454063665) (lf 936849886690279432) (lf 62129454063665) (lf 62129454063665)) (lf 100064014286859)))) (node (node (node (node (lf 1597573) (lf 7114276871) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 117660227125306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909071) (lf 1130496974353940492) (lf 15503909071) (lf 15503909071)) (node (lf 811059) (lf 675616915825278988) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 83571340165144) (lf 647215) (lf 647215)) (node (lf 102266259726498) (lf 15301640282) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101206733) (lf 1130491477735243802) (lf 15101206733) (lf 15101206733)) (node (lf 17249018081) (lf 738678305724858400) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408773) (lf 1116987273641672748) (lf 14295408773) (lf 14295408773)) (node (lf 3959873587) (lf 8855446078252865290324) (lf 3959873587) (lf 3959873587)) (node (lf 1810637) (lf 1103486373450989606) (lf 1810637) (lf 1810637)) (node (lf 3178801) (lf 8781532989073698357310) (lf 3178801) (lf 3178801))) (node (node (lf 10805797005) (lf 8486529193584326639668) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078634) (lf 9150666047623862812768) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500755045) (lf 134703328460868) (lf 66527500755045) (lf 66527500755045)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 98966247473176) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 8855392020763685584954) (lf 125906229436549) (lf 125906229436549)) (node (lf 113263389532354) (lf 1130491477332590612) (lf 113263389532354) (lf 113263389532354)) (node (lf 1859763) (lf 828750302298767380) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 9150666008041444212760) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 15301853284) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 137999044902938) (lf 5839151123) (lf 5839151123)) (node (lf 3211529) (lf 855774095059959844) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 8486322028001467220020) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 1117009264277127252) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288929) (lf 1130507971483648042) (lf 6510288929) (lf 6510288929)) (lf 3195205)) (node (node (lf 270367) (lf 837769593363054646) (lf 270367) (lf 270367)) (node (lf 96114251522628260181950494) (lf 9150666050922397696102) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15906676941) (lf 138004682096728) (lf 15906676941) (lf 15906676941)) (lf 3473779))) (node (node (node (lf 9739988966106397196292) (lf 123155503644696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 8855473085556978401338) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 1103496267847827476) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 7674755343157132083220) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 7896044227642150830124) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 963882477557563468) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364932) (lf 1130514567882424352) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326223) (lf 855777393594843178) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 131953475846196) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 9150611998930776129622) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913024067) (lf 1130514568956166192) (lf 6913024067) (lf 6913024067)) (lf 3424597)) (node (node (lf 53328528744465) (lf 918834387998048310) (lf 53328528744465) (lf 53328528744465)) (node (lf 1728707) (lf 1130493675550572552) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 675614716802023432) (lf 132507192058063) (lf 132507192058063)) (lf 3441023))) (node (node (node (lf 11611021453) (lf 8412670144302153367576) (lf 11611021453) (lf 11611021453)) (node (lf 101166882275464) (lf 123159530176596) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695947) (lf 1103478675795738646) (lf 1695947) (lf 1695947)) (node (lf 136905708437688) (lf 747680007421476886) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 29138736029701) (lf 918828888023990316) (lf 29138736029701) (lf 29138736029701)) (node (lf 1369155862660497452) (lf 963886874530332756) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 66526426882073) (lf 1130507971080994852) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277089) (lf 104465953521726) (lf 3277089) (lf 3277089))) (node (node (lf 828750302635278484) (lf 8265105214304626065460) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416622745) (lf 1117018059967332442) (lf 12416622745) (lf 12416622745)) (node (lf 1099008066820260004) (lf 16845832296) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342687)) (node (node (lf 2886000675) (lf 8486511180285328752694) (lf 2886000675) (lf 2886000675)) (node (lf 15369609413) (lf 134699301928968) (lf 15369609413) (lf 15369609413)) (node (lf 1657386792259289136) (lf 1071931485487562760) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 14227767303))))) (node (node (node (node (node (lf 155653) (lf 15301640203) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1026920779055136822) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1130534357481406472) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507057660081) (lf 6124985642184786214924) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918828891648401540) (lf 954846692342661144) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502292496) (lf 1130507970141470742) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056413) (lf 101165136936982) (lf 2056413) (lf 2056413))) (node (node (lf 117108257235091) (lf 8855392013067104190508) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 8855401042256591503444) (lf 11879702701) (lf 11879702701)) (node (lf 12691900403601495457816) (lf 134701180977188) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3309861) (lf 1071964475802632260) (lf 3309861) (lf 3309861))) (node (node (lf 50031738740763) (lf 1008905279020679220) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 131948912394330) (lf 1531963) (lf 1531963)) (node (lf 61029942616103) (lf 1130514569895690302) (lf 61029942616103) (lf 61029942616103)) (lf 3424613))) (node (node (node (lf 1089541) (lf 131948912394247) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 12483117114) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027366537) (lf 1130507969470382092) (lf 14027366537) (lf 14027366537)) (node (lf 2007267) (lf 101164465717260) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 1008889887871205400) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 1032282) (lf 3020251173) (lf 3020251173)) (node (lf 132505178579089) (lf 1130500273828397082) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195139) (lf 7674701306558673305632) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 8855473077860397006892) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550856883) (lf 9150611997831264501844) (lf 12550856883) (lf 12550856883)) (node (lf 8523620431) (lf 1103496269055787046) (lf 8523620431) (lf 8523620431)) (node (lf 3375413) (lf 1071961172301512766) (lf 3375413) (lf 3375413))) (node (node (lf 14832377997) (lf 8855473082258443518004) (lf 14832377997) (lf 14832377997)) (node (lf 483381) (lf 9150621013826612281444) (lf 483381) (lf 483381)) (node (lf 1621361844068098150) (lf 134703731114058) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3244399))) (node (node (node (lf 11074117765) (lf 8486313005409049673752) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 963872583295090746) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 1103475377126588436) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007253) (lf 828753600833699860) (lf 2007253) (lf 2007253))) (node (node (lf 10805715085) (lf 7896017206044386557996) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 16107044970) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1130494776672829472) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 855785095410728998) (lf 3178765) (lf 3178765))) (node (node (lf 819742003801809042) (lf 8486340042399976734772) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1098979476296204436) (lf 1080981565830021206) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 141302345375905) (lf 134701583761450) (lf 141302345375905) (lf 141302345375905)) (lf 3260747)) (node (node (lf 253975) (lf 12214550582) (lf 253975) (lf 253975)) (node (lf 105015844192414) (lf 1117024657439916144) (lf 105015844192414) (lf 105015844192414)) (node (lf 62129856929895) (lf 5903624711100845686792) (lf 62129856929895) (lf 62129856929895)) (lf 3424633))) (node (node (node (lf 1187977) (lf 136349643374616) (lf 1187977) (lf 1187977)) (node (lf 12416589991) (lf 117661435084876) (lf 12416589991) (lf 12416589991)) (node (lf 8707854109071898083468) (lf 1103512760522489876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781975) (lf 1071938082557329428) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 8486529206778466173004) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 134700912672800) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 936849889374634032) (lf 3277079) (lf 3277079))) (node (node (lf 10330573011789929414664) (lf 8855355988668131672116) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 9150666042126304673878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 138000521297968) (lf 15369789603) (lf 15369789603)) (lf 3277145)) (node (node (lf 10805829785) (lf 954863185017077814) (lf 10805829785) (lf 10805829785)) (node (lf 55531042086981) (lf 1103478674856214536) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957436039342) (lf 7010483398720960593928) (lf 131957436039342) (lf 131957436039342)) (lf 94564040146951)))) (node (node (node (node (lf 286731) (lf 868363) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1080963973644107830) (lf 12013887651) (lf 12013887651)) (node (lf 1695939) (lf 1130488178260787212) (lf 1695939) (lf 1695939)) (node (lf 1085498367919390896) (lf 7010429357724455305228) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385041) (lf 8486466127796380549144) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 125358687682646) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396716473473078755344) (lf 1130517865746268182) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007277) (lf 82470352125974) (lf 2007277) (lf 2007277))) (node (node (lf 10268876933) (lf 8265105209906579554348) (lf 10268876933) (lf 10268876933)) (node (lf 16174686381) (lf 1026937269984641108) (lf 16174686381) (lf 16174686381)) (node (lf 6107521051) (lf 1130534359360454692) (lf 6107521051) (lf 6107521051)) (node (lf 3260711) (lf 114361558040656) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 1080962874132348980) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959775259) (lf 131949851967578) (lf 3959775259) (lf 3959775259)) (node (lf 16040911075) (lf 138001460691006) (lf 16040911075) (lf 16040911075)) (lf 3408231))) (node (node (node (lf 4630585349) (lf 7822194189957278826520) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 918836584605384762) (lf 15369347237) (lf 15369347237)) (node (lf 58829174300739) (lf 134699570364428) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 9150611964845915668504) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 131956428636256) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 1103489671180615706) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293443) (lf 87967910264864) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279848181766) (lf 1116987273641803820) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824083) (lf 9150621005030519259220) (lf 12550824083) (lf 12550824083)) (node (lf 8523571231) (lf 137999850209318) (lf 8523571231) (lf 8523571231)) (node (lf 3408183) (lf 1071964470836396100) (lf 3408183) (lf 3408183))) (node (node (lf 120957017735308) (lf 1116991671688314932) (lf 120957017735308) (lf 120957017735308)) (node (lf 34638576148511) (lf 125352782151780) (lf 34638576148511) (lf 34638576148511)) (node (lf 1630363545429098570) (lf 1130534361910591562) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3408241))) (node (node (node (lf 13221798021) (lf 8412535036313332006936) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 102263037837370) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104516) (lf 134702523645972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147495) (lf 855785094202769428) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 100067101294636) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 16107159664) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 1130500274231050272) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293453) (lf 101166210547750) (lf 3293453) (lf 3293453))) (node (node (lf 963870386419851410) (lf 116560312827956) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638307581975) (lf 8486511197877514797142) (lf 34638307581975) (lf 34638307581975)) (node (lf 1153045214430625952) (lf 134702523875376) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3178833)) (node (node (lf 12819112095) (lf 12214681654) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1130484879457419272) (lf 1597507) (lf 1597507)) (node (lf 69826572574823) (lf 666607517547266056) (lf 69826572574823) (lf 69826572574823)) (lf 3539321))) (node (node (node (lf 352267) (lf 8412634115505134338072) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 126457528238156) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 1130491477466808342) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264484952) (lf 7674566193072293806102) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161207443) (lf 123156845821996) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 8855473095452583051340) (lf 12819226791) (lf 12819226791)) (node (lf 16577650839) (lf 1103473179177041956) (lf 16577650839) (lf 16577650839)) (node (lf 3162395) (lf 909823887658270768) (lf 3162395) (lf 3162395))) (node (node (lf 88520954929289) (lf 8265096207105371308084) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 1035951066443415642) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 57731139264581) (lf 138001461477438) (lf 57731139264581) (lf 57731139264581)) (lf 3440987)) (node (node (lf 15100813465) (lf 8855401025763917086774) (lf 15100813465) (lf 15100813465)) (node (lf 11953940565911115702276) (lf 1103486371437723656) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 62129856913489) (lf 8781370829800298774536) (lf 62129856913489) (lf 62129856913489)) (lf 12080021515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1032203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1116992771602710582) (lf 55528894341157) (lf 55528894341157)) (node (lf 1892559) (lf 1103473177566429196) (lf 1892559) (lf 1892559)) (node (lf 974947) (lf 666609716570521612) (lf 974947) (lf 974947))) (node (node (lf 647179) (lf 963853891597418520) (lf 647179) (lf 647179)) (node (lf 95669055742114) (lf 136353804124246) (lf 95669055742114) (lf 95669055742114)) (node (lf 15101206735) (lf 137998776467478) (lf 15101206735) (lf 15101206735)) (node (lf 8523735103) (lf 882806692369694746) (lf 8523735103) (lf 8523735103))) (node (node (lf 117108257235077) (lf 963864886713696300) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 116556688998484) (lf 1466419) (lf 1466419)) (node (lf 1843421) (lf 1130500274633703462) (lf 1843421) (lf 1843421)) (node (lf 3195179) (lf 130854232637528) (lf 3195179) (lf 3195179))) (node (node (lf 102815008776339) (lf 8486511179185817124916) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 1026943868799320160) (lf 105015911276699) (lf 105015911276699)) (node (lf 16577781927) (lf 1130534361105285182) (lf 16577781927) (lf 16577781927)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 774702705905336344) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 8412670162993851039802) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855918090) (lf 1130485979774369812) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 675621313871790100) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 1035911485635477528) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 15301689444) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 134700509888538) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 936849888569327652) (lf 3547567) (lf 3547567))) (node (node (lf 118207768879251) (lf 1116987274044571692) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557072917) (lf 116556689129556) (lf 3557072917) (lf 3557072917)) (node (lf 12913288354633530064926) (lf 1130500274902138922) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3309887) (lf 114356189331536) (lf 3309887) (lf 3309887))) (node (node (lf 2214846491) (lf 1116991672091082804) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 1080990361923174502) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16175177957) (lf 1130534362313244752) (lf 16175177957) (lf 16175177957)) (lf 3359091))) (node (node (node (lf 319495) (lf 116558433779736) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 1008908579568877626) (lf 12282355879) (lf 12282355879)) (node (lf 112713566560397) (lf 1103489670777962516) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 855765298966937620) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 9150404810258172526636) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 9150539935839179931724) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 1130507970812559392) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 909818390100131878) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 125356405981236) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 8486529212276024311894) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 1103489672657010736) (lf 6913040483) (lf 6913040483)) (lf 3342673)) (node (node (lf 855771900802187414) (lf 918834385582129206) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14161584323) (lf 1103469878763061256) (lf 14161584323) (lf 14161584323)) (node (lf 110620845065368920025317422) (lf 828744803935240200) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359103))) (node (node (node (lf 81000834017446539126980612) (lf 9150503878454858579992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882275492) (lf 13691240524) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027448523) (lf 1130494776001740822) (lf 14027448523) (lf 14027448523)) (node (lf 141303956299961) (lf 828752501456273430) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220629) (lf 131952938975276) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9150666036628746534988) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 1130500274499485732) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178785) (lf 882809992917844030) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349897) (lf 9150539922645040398388) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297269) (lf 1035953265466703962) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603336999258325028) (lf 138002669437008) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277151)) (node (node (lf 1335331) (lf 1035927976699183158) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1130514566271811592) (lf 117111747289283) (lf 117111747289283)) (node (lf 1657386792662138960) (lf 101164197281800) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 12482723851)))) (node (node (node (node (lf 1335443) (lf 1026943867054456839) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 12482986042) (lf 11611185315) (lf 11611185315)) (node (lf 126458200178882) (lf 1103478675124649996) (lf 126458200178882) (lf 126458200178882)) (node (lf 679987) (lf 828753600296828940) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 8412724187497681911832) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 15435874394) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 1130493676758532122) (lf 16174948557) (lf 16174948557)) (node (lf 17248952545) (lf 828753601639006240) (lf 17248952545) (lf 17248952545))) (node (node (lf 14295670933) (lf 94566456442924) (lf 14295670933) (lf 14295670933)) (node (lf 12282405043) (lf 9150593983432754987092) (lf 12282405043) (lf 12282405043)) (node (lf 6510305367) (lf 1130507971215212582) (lf 6510305367) (lf 6510305367)) (node (lf 3211569) (lf 909831584239665214) (lf 3211569) (lf 3211569))) (node (node (lf 10403094669) (lf 8855464075059188760628) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998078618) (lf 1080987064327864416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642343) (lf 134703328591940) (lf 66528037642343) (lf 66528037642343)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 7822230218754297856024) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 9150539925943575281722) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13826097355) (lf 1103472078591655956) (lf 13826097355) (lf 13826097355)) (node (lf 1728691) (lf 7674566191972782178324) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1080947481909264408) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 15435907174) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1130534358689366042) (lf 14430150867) (lf 14430150867)) (node (lf 3227913) (lf 909817290588504100) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 8855256909476329340980) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098979476296319140) (lf 1008923970718351446) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510223393) (lf 1130514568553513002) (lf 6510223393) (lf 6510223393)) (lf 3227973)) (node (node (lf 2080595991) (lf 837769594705231926) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 1080990362862747750) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906676909) (lf 134706147213416) (lf 15906676909) (lf 15906676909)) (lf 3506547))) (node (node (node (lf 1188959098322862084) (lf 125354526933016) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1035927981531652258) (lf 1035930177333149754) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854109071898132676) (lf 1130517865612050452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986667575) (lf 909808494495481876) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 837764094731173932) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 9150548943038434689100) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653364884) (lf 1103496268653133856) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195157) (lf 855777394668585002) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 136351522422836) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 1026938371241181270) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913024035) (lf 1103496269726875696) (lf 6913024035) (lf 6913024035)) (lf 3473749)) (node (node (lf 1297054836638023696) (lf 8412670160794827784246) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1859779) (lf 1103473177297993736) (lf 1859779) (lf 1859779)) (node (lf 132507192058031) (lf 675614717875765256) (lf 132507192058031) (lf 132507192058031)) (lf 3473791))) (node (node (node (lf 13758505101) (lf 8486457120597125791768) (lf 13758505101) (lf 13758505101)) (node (lf 101166882259080) (lf 125358553464916) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040714443) (lf 1130500273559961622) (lf 16040714443) (lf 16040714443)) (node (lf 140754200461496) (lf 765694405930991638) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 46732801155093) (lf 8855355984270085161004) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 8265105231896812109908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 1103489671851704356) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326241) (lf 1071961177267748926) (lf 3326241) (lf 3326241))) (node (node (lf 828746454143238280) (lf 8412679166894570913844) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 125352782102618) (lf 16711622837) (lf 16711622837)) (node (lf 1099004218327990436) (lf 134706147819630) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)) (node (node (lf 3422904355) (lf 8486529194683838267446) (lf 3422904355) (lf 3422904355)) (node (lf 13758931077) (lf 137997836812296) (lf 13758931077) (lf 13758931077)) (node (lf 132507192107185) (lf 5534689831825006821388) (lf 132507192107185) (lf 132507192107185)) (lf 14227767307))))) (node (node (node (node (node (lf 286725) (lf 15435874311) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1035927976967716918) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1103463281961631756) (lf 117111747289221) (lf 117111747289221)) (node (lf 141303419117745) (lf 6272559594774731063308) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 139275) (lf 963853889181499416) (lf 139275) (lf 139275)) (node (lf 90067113590792198824411146) (lf 14228111444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 1103489670912180246) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2105589) (lf 1071957876451164182) (lf 2105589) (lf 2105589))) (node (node (lf 12147925139) (lf 9150539918246993887276) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849709) (lf 9150548947436481200212) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987498008) (lf 134701181108260) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3162407) (lf 936859785516154954) (lf 3162407) (lf 3162407))) (node (node (lf 10404224882845061103626) (lf 1026919677798596660) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228341811) (lf 136347495776346) (lf 4228341811) (lf 4228341811)) (node (lf 13208400242012188368994) (lf 1103496270666399806) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3457381))) (node (node (node (lf 872488965) (lf 131948912394251) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 131953878499386) (lf 125906229436579) (lf 125906229436579)) (node (lf 13960249480) (lf 1130514566540247052) (lf 13960249480) (lf 13960249480)) (node (lf 2007251) (lf 8781505939988143390732) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 8486529178191163850776) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 125359358771296) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 134702523695130) (lf 16175079633) (lf 16175079633)) (node (lf 3219847) (lf 855771896036704288) (lf 3219847) (lf 3219847))) (node (node (lf 47832447000599) (lf 9150620983040286703660) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 1026937271729553492) (lf 12282388643) (lf 12282388643)) (node (lf 8523620383) (lf 1130517866820010022) (lf 8523620383) (lf 8523620383)) (node (lf 3391797) (lf 1071961172301643838) (lf 3391797) (lf 3391797))) (node (node (lf 14832279693) (lf 9150620987438333214772) (lf 14832279693) (lf 14832279693)) (node (lf 483373) (lf 1035953267077333092) (lf 483373) (lf 483373)) (node (lf 1621361844068098148) (lf 138002265997386) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 8855247886883911794712) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1008908577555562554) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 1130496974890811412) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007221) (lf 7674593213570546450452) (lf 2007221) (lf 2007221))) (node (node (lf 11879456909) (lf 8486313016404165951532) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 16643981418) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 963886882651390098) (lf 1103475377931894816) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3195149) (lf 882806693175001126) (lf 3195149) (lf 3195149))) (node (node (lf 963857191877664914) (lf 8855274923874838855732) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1499191) (lf 1117010363385856086) (lf 1499191) (lf 1499191)) (node (lf 140752589652176) (lf 138000118644778) (lf 140752589652176) (lf 140752589652176)) (lf 3342667)) (node (node (lf 516127) (lf 123157516910646) (lf 516127) (lf 516127)) (node (lf 105015844126878) (lf 1103458883646619656) (lf 105015844126878) (lf 105015844126878)) (node (lf 69826572574827) (lf 828743704423596040) (lf 69826572574827) (lf 69826572574827)) (lf 3449251))) (node (node (node (lf 1253513) (lf 10201579544) (lf 1253513) (lf 1253513)) (node (lf 11879637129) (lf 13690945612) (lf 11879637129) (lf 11879637129)) (node (lf 1695823) (lf 1130534358286712852) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 6051252714582900473878) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 8855464088253328293964) (lf 11745452199) (lf 11745452199)) (node (lf 5973401623) (lf 137999447556128) (lf 5973401623) (lf 5973401623)) (node (lf 3293463) (lf 101166881636400) (lf 3293463) (lf 3293463))) (node (node (lf 88520954929301) (lf 9150503893848021368884) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 1080981566769725526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 1103512762401538096) (lf 15504007363) (lf 15504007363)) (lf 3293529)) (node (node (lf 15100813471) (lf 8265105215404137693238) (lf 15100813471) (lf 15100813471)) (node (lf 11953868503918561476612) (lf 1130500272620437512) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1080995317645164718) (lf 7674566185375712411656) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 94565113888779)))) (node (node (node (node (lf 286739) (lf 16107044875) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 100064014712886) (lf 15235113123) (lf 15235113123)) (node (lf 1761475) (lf 1130491476795719692) (lf 1761475) (lf 1761475)) (node (lf 9445818464107209818288) (lf 7231790286609372577804) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 647185) (lf 963853890255241240) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 126458199326806) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448525) (lf 134700241453078) (lf 14027448525) (lf 14027448525)) (node (lf 2007261) (lf 1071939182068957206) (lf 2007261) (lf 2007261))) (node (node (lf 12147957909) (lf 8486466138791496826924) (lf 12147957909) (lf 12147957909)) (node (lf 132503030833297) (lf 116555346821204) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 1103475378334548006) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309863) (lf 114361558171728) (lf 3309863) (lf 3309863))) (node (node (lf 10671579283) (lf 1116991671688183860) (lf 10671579283) (lf 10671579283)) (node (lf 34638576115755) (lf 136347898544218) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007335) (lf 134702925938750) (lf 15504007335) (lf 15504007335)) (lf 3424615))) (node (node (node (lf 1409392645) (lf 7895981166252251250712) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 8265060181606887161914) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 134699570495500) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 828744804740546580) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 1026904286380720152) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 136354475212896) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609906966672) (lf 1130511268944838682) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3318163) (lf 1071944679627096096) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 94566456573996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 1035944470984310868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12913153246644708950046) (lf 1103512761730449446) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3522871) (lf 936859779073704010) (lf 3522871) (lf 3522871))) (node (node (lf 120956615032972) (lf 98964503085108) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216705591) (lf 9150666049822886068324) (lf 69823216705591) (lf 69823216705591)) (node (lf 1630363545429098538) (lf 134704133767248) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 102264782405656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419427) (lf 8412724206189379584058) (lf 11745419427) (lf 11745419427)) (node (lf 1495239061920104460) (lf 138001058529300) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147479) (lf 936849887495585812) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 7896026213243641315372) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 16644030584) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 134702523744288) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326221) (lf 101166210678822) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 8855446079352376918102) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589553824) (lf 138001058758704) (lf 140752589553824) (lf 140752589553824)) (lf 3211601)) (node (node (lf 10671579287) (lf 131953610063926) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1103464381204840456) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324327) (lf 666607518621007880) (lf 69826438324327) (lf 69826438324327)) (lf 3187075))) (node (node (node (lf 614411) (lf 8486421091800106762264) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 13691076684) (lf 12416491657) (lf 12416491657)) (node (lf 647243) (lf 1103472078725873686) (lf 647243) (lf 647243)) (node (lf 206716307161192) (lf 720658409657204758) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12013756563) (lf 125355869110316) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 9150621000632472748108) (lf 16040452263) (lf 16040452263)) (node (lf 135254360342678) (lf 1103475378200330276) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195163) (lf 936845485422542896) (lf 3195163) (lf 3195163))) (node (node (lf 101715631349911) (lf 8412670159695316156468) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 123152416637018) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139018789) (lf 134703329247300) (lf 57731139018789) (lf 57731139018789)) (lf 3473755)) (node (node (lf 15100813457) (lf 9150548930943806783542) (lf 15100813457) (lf 15100813457)) (node (lf 13758931139) (lf 1130507969201946632) (lf 13758931139) (lf 13758931139)) (node (lf 62129856913457) (lf 738665111585325064) (lf 62129856913457) (lf 62129856913457)) (lf 12214255623)))) (node (node (node (node (lf 1204357) (lf 1026937269984591879) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 112162668904506) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1892567) (lf 1130494775330652172) (lf 1892567) (lf 1892567)) (node (lf 974931) (lf 666609717644263436) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 1008889885857890328) (lf 385055) (lf 385055)) (node (lf 102266259734699) (lf 14362329174) (lf 102266259734699) (lf 102266259734699)) (node (lf 16174948559) (lf 1103512760656707606) (lf 16174948559) (lf 16174948559)) (node (lf 1720444884563640382) (lf 936849887898239002) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136316053) (lf 94565114265644) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 8412724220483030745172) (lf 3691421747) (lf 3691421747)) (node (lf 14832804045) (lf 134702523793446) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 130854232637544) (lf 3244331) (lf 3244331))) (node (node (lf 102265185853586) (lf 9150593965840568942644) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015911211163) (lf 8855473106447699329120) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108016365720846502) (lf 1130514570298343492) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 9150359763266782461976) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 8486457139288823463994) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 1130488178797658132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 675621314945531924) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 1080947480969691160) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 131956697071716) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 137999044771866) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 101166076330020) (lf 3383707) (lf 3383707))) (node (node (lf 100615985504407) (lf 100067638165556) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 9150666041026793046100) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843297) (lf 134702523826218) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1071971067906162768) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832476190) (lf 1117019159479009382) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 16175177933) (lf 16442523736) (lf 16175177933) (lf 16175177933)) (lf 3391859))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 1026922976736215098) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323589) (lf 1103492969312894996) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800631) (lf 7674728321559367811092) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252833928) (lf 819749698637578284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 963882476483821644) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 1103489671583268896) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260687) (lf 91266445148198) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 126455917625396) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 1026938369899003990) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 1130511270421233712) (lf 7181475939) (lf 7181475939)) (lf 3375445)) (node (node (lf 1318945) (lf 8486421108292781178934) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1130491476527284232) (lf 15235326147) (lf 15235326147)) (node (lf 110621361578709332299202606) (lf 7010438362724686807048) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3383707))) (node (node (node (lf 9887797121270329483274) (lf 7896161310237346398232) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 96768164659336) (lf 117661971955796) (lf 96768164659336) (lf 96768164659336)) (node (lf 1712335) (lf 1103475377260806166) (lf 1712335) (lf 1712335)) (node (lf 140754200477940) (lf 738672808166719510) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29138736029715) (lf 136350985551916) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695672337) (lf 1080976069211586636) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769431) (lf 134702523777060) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 936853188446388286) (lf 3211553) (lf 3211553))) (node (node (lf 6789122479188201341064) (lf 954862085505450036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 125351439925338) (lf 12416639129) (lf 12416639129)) (node (lf 1603338648727093284) (lf 16443179096) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3293535)) (node (node (lf 2617548835) (lf 100064014581814) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 1103496267042521096) (lf 125908377182403) (lf 125908377182403)) (node (lf 1657386792662138928) (lf 855758701897170952) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 13690830855)))) (node (node (node (node (lf 1597587) (lf 1117015860944044043) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 123157785346106) (lf 12148056227) (lf 12148056227)) (node (lf 1712325) (lf 1130500272888872972) (lf 1712325) (lf 1712325)) (node (lf 1666396739890462770) (lf 7453250294686092181516) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302673) (lf 8486511163792654336024) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 868442) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432081) (lf 1130494776270176282) (lf 14027432081) (lf 14027432081)) (node (lf 141303889133792) (lf 936849888300892192) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 117110136283269) (lf 9150593961442522431532) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1008922873220038740) (lf 12550840499) (lf 12550840499)) (node (lf 8523620443) (lf 1103489671985922086) (lf 8523620443) (lf 8523620443)) (node (lf 3244337) (lf 909831585313407038) (lf 3244337) (lf 3244337))) (node (node (lf 14832328853) (lf 9150611980239078457396) (lf 14832328853) (lf 14832328853)) (node (lf 1126004372998013082) (lf 1117015861346893920) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642341) (lf 1103512763743715396) (lf 66528037642341) (lf 66528037642341)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 7896017195049270280216) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 954865384040333370) (lf 1368103) (lf 1368103)) (node (lf 13691871426) (lf 1130493676355878932) (lf 13691871426) (lf 13691871426)) (node (lf 9224480056518695862450) (lf 720657310145576980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 1116976278928293912) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 131956831289446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1103472079396962336) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 90166933520420) (lf 3260681) (lf 3260681))) (node (node (lf 118208171532435) (lf 9150404814656219037748) (lf 118208171532435) (lf 118208171532435)) (node (lf 1098979476296319124) (lf 1026938369496268886) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287299617) (lf 1130517867088445482) (lf 53332287299617) (lf 53332287299617)) (lf 3260741)) (node (node (lf 4228112411) (lf 112162400469046) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1117019159881777254) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906480301) (lf 138004682096744) (lf 15906480301) (lf 15906480301)) (lf 3252619))) (node (node (node (lf 1188963496369373188) (lf 126454038577176) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879637157) (lf 102263037968442) (lf 11879637157) (lf 11879637157)) (node (lf 8117504253868195217548) (lf 134700107235348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712130791) (lf 936830092259754004) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 8486340038001930223660) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 112158642487372) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 1130517866417356832) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 8781505956480817807402) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233365) (lf 12080627764) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802102669479) (lf 8855473100950141190230) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181459523) (lf 1130517867491098672) (lf 7181459523) (lf 7181459523)) (lf 3490133)) (node (node (lf 10625756950164884619280) (lf 954863183674900534) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161633475) (lf 1130494775062216712) (lf 14161633475) (lf 14161633475)) (node (lf 131957436235982) (lf 8781325793804024987656) (lf 131957436235982) (lf 131957436235982)) (lf 10200743947))) (node (node (node (lf 11610988677) (lf 954846691000483864) (lf 11610988677) (lf 11610988677)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 134702523662358) (lf 1958095) (lf 1958095)) (node (lf 2056379) (lf 792716003695263766) (lf 2056379) (lf 2056379))) (node (node (lf 10182981044251920580612) (lf 9150503889449974857772) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11216124826914795126800) (lf 8412679184486756958292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 1103492970386636836) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178789) (lf 909834889216999492) (lf 3178789) (lf 3178789))) (node (node (lf 828750302635278472) (lf 8486466143189543338036) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614280857) (lf 126450951569498) (lf 136901614280857) (lf 136901614280857)) (node (lf 9003074083391570215076) (lf 138004682702958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 11208532131) (lf 1026920777712959542) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 134699302060040) (lf 15369674949) (lf 15369674949)) (node (lf 141303419363537) (lf 5682263784414951669772) (lf 141303419363537) (lf 141303419363537)) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p38271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ff46b48fff06323f741588d4b05a601b402a867f1f72027436a86a90e163fea7ffcffd1ad23fa4675867f016e30147f381d3078618dc315827106d53ff615c8d0d1a6207dc18c86830cfe0bd416082e9053600747e08cbd00d63ee41e280bd1fc633aa1e2c2cd00aa19fc04e86d50d520f0c385834704890ae67ee83190cfe0ad415c8d4b1ad201b416583c50366074c0e68c9919d63ee402980bd013a1b54354870b1f6634c47fdcfc51f870d1c1e14fb38cfe3ecc1e147b18f621c1a7d8c1bd02510f161e283471fba0c6415c8d691ff6301405c80511f6233ac15a8d4b059619fc1e382ed034634c46338fc500521c1c35186b900b235fc0a9835b19313ec67d88ffb18093ec67e982ed1a6219fc1e18fdd06320ae46b482b51a9607ec16583471f623f0a7fdc26f1afd3fde3e787069fbb30c418c8ff31fd233ac05880690d063fdc6a582c51ffa074c0e88c99197a3f740ab8ffa9fbb014c7dc8fbf1fba0274169825f1a613ff618c8fe71fe53fee1368c049ff31f443774ff798620c647f98fe919d602c47df82e300d20a7433f82af0536343400e802100623f0465e80710d8a1a8c37683c7014e074c2208c991b5a037c7fac50d03113fce341867f05860b1c1748fee9fe30b1c7f7c20105353fb604e8feb8dde1f443694fe9839a3f9e33f8fe585c60f1a18cc3191afd3f7606f80531fb93d0e05e81dd013a368437a43199f92352c33f8f431fc633ac18c8d6907860d1c1ad8359193234c402981fb05a609ac13882451a1a3014383802b016e055c35186b900b13f8e33f8fe1839a0f1a18ccfc91a960c6414f8d0d1e8633ac1378c0500a202f47df82cb00da3f4c0e981d1193232f47dc81571fbf037c04e8fdd8da21b4c36a86a30d4e1aa437a86ef0dc6077c0c4851d02553f4e33f83c69f8307446df4f438cfe3d0c1e14fb781c205127a1cfc91a960c641718d69053e34341518c3105da34c40fd82c9068e0d6c64c826f180a3ec4675819b03463d0a7d8c055048a1c1c35186b901723efc7d88157000a01627d8c05502ae04a47d7c2451e971b943d3870c9e8732f406f81bd00aa319c1378c0502a600a405c8911825201643f2c6df0f631f3c35c47458fa21b7218cc67f07863ebc18c891d0e8a19fc1e382ed07863f047e48d4b0c6e18ac1d58c9906d63edc1bc83770caa246c41886971e863d023a2c7e51f823f246a5809f03a607440e68c99197a037c3a287b0863319fc1e18faf0cfe3f246a58fb11fa60f1c17683c3125e238c7e0891111de18dc3158c9906d63edc1bc837106ee12dc49a88cb1072193c7a083191e961f047edc7d70f693f66229843c9f633ec47ed4fb79fb2036406f8fb69fb732647e98fc10cfe14a43d8850d197a065c7e480d91a963f66029867f07860f1c1a382c905da04bc6988fd78dce07ec1228fd58d5e1c3a7e9c1d1197a3f4628687b09f9f1f643cdc7d30f353f36387809d0d5e1b627e5c67f1f793f2633f82e9052d3f1e33f835b07853efe0d9867f036a06dc7df4fc583f609127e0c1b31f813f0e7d78c98922319fc48883c29f8319fc0e281c11f7f326465e8fbd81d2065a7ddc2f9013a1c6c6d0c7cf0da11d1665e8ceb1f7201ac342867f0a1a245c46e8285031206b40d586ef0de2010c04286a70d56110c3698745086602741e780bf1b4211646da4fb988de1ec65778dac8d631ac43d84fb58c961a5c7a1866c922324447da4fb79b7e32f27dac6830d0218cc31586230af219dc1fd83f3125a246c47f843f085636b2488cfaf122136fe33f819692233ecc6dd86830c6e18d4319862b0c4632641b5857b0af236fc2cb84ef09ce1a0c340890f0b3a244420f826b0c1d1ade35b878b0b0d3d1e3258f469f670d646bf4fb1878a3ebe1ad8d7e878b19fc1e1c3c5014a0f0a7d6c67f05e217a405383c68e5f19141fc851709b51ad635a872e84170824105863e9f57134c7d4c75f0ce21ace35987ca9f4f04ec1b547278fa61c9a7d2c647063a0cfa7d1c6410d3219da7d0c64b0ce13e7e10180228e571f5c3954f9d822206aa7cdc645097a146408884dc9f33049c1a847b98f72187a3adc7c70eb53e5e07880ef0c7d1bae35986ea9f2b1d5c3b4c7d70ed13e4e32086768ec31f5c3b04f918cfe0e741cf832b05293e3e28d807d03de06b27c6c2e905253e2e17382949f13190c2bc869109b53e1e25984d09f0b0e741d08f8384023e0617482949ed30f647b44aef88f62b9e1ec844095cb2b9457385990b3e2bba573caf50b362bb2572cae915ce1674572467d8d3619f2000c00700020b341238f7f85fa3df63838f7b8f9e1c6a1d0c67f07413de63d386e4840b0c7c19e42038406081431f4f778a2611827bac65f0cf5122623484889ee7144c2324f718c8219f27b7c0d106253db63e7874c9ed70b942f34f6988f610e27b3c5450a861a4a7b2c50d17e93d8e32382310b0111461e984511ec311d421c42278476089c0114f5f8ca2140c3384f5d8a361a4a7adc2eb052d3d6610382929eaf10ac2d84f558cde15cc7a9c7c30f071f4c3c14f518856143a7a7c5931e753d3607380f103553d2e2ab861e9e93125425480aa9e8f19bc7a2c6971e871f043eac7d70fa93d0632784fb0ce13cfe79f8b1b09e62d3a79fc4f709fa2c1279ec6510ce1172e25f84c1004517262e485cb01393cee10382e704b9) (ReplayFast.packedGroup 6 0x3fcc64a881b057211c403786ab01121a0c340867f0c6618ac174829b1fc600740fa8fc1207e0f1405e860b0b2e339c2f7858517022ed4215808315d940fe0db81bd1935325640d82b908e201bc17b86ab011219fc64a8c7905d20a6c7f1801d03ea31b47e080bd18d206d41e24c958b56325281ec7152077400c17e4c958d061a04319862b0c16165c64a85ef0b0a2ed281ac08905ee40c2609c4e71685283e14f8c12941b283c50685cd140d40b6014805890370ae404486ab0d061a04319862b0c16165c69685ef20290bde044881b05ed3f0e5778d228bb31f4436342f78572022417b8fc30bb21aaa17bc1d31f960bdc04482b9205a327c2c28cbaa05b0ae47e182f70b561a0c340850d171217343058b849fb715cc30f8fdb0f010e361c68a4a9f87074c7e5900d05721aac16880890cfe3444650805515de40b469e84710382143404e86d30daa1a9c35486ef0e1640d47e18244a06b003c0c442f783a63f2c15c86ab05a2022457782f7103634446508d3d08e601bc81680550cfe070404e86d50d520f0c3858347049540b606080b91a7e108c5f1481b83a619fc174829705360f2c10e835b04e90bde0e98fcb05721aac168808905ee17642d590111036327a808c06d00aa07ec6ab8b7f85121c24412c7d10e29206e15c80890d5617642d586330c5614342cb8b7e8bb301b40e98aef1f9632c469181c103f611cc1e280c10172368c2118bf485ef01b45778fcb05a220942f782f70bb232c469181c100aa355c2398fcc8f4b404438545d98b56176402a90351035176623885ab00da1764354870b1aae34b22ecc6d50f4a02742ec852d153d20967e582d1205a11c42d585d50f4a1aa43858824a06f01546ab48258d061a043058825170a355c81ac50d193d40b6151806d15de0b446138d2300aa355c23987090e161a9c35486ef0daa1e942ea828315de3f2c65882d108e6070404e8187017a037466d81a318b1296e33f8a5b1769409e6918bf51aae02e47bf500b8da21f3c3624ffd808e0212494c923124b24a42e389249fb311d47ec4d7b8daa02726b2c1f50535355e0fd82468d57022415c86ab03a63f2c7fe8ca51a6a345481c86330c562bbc6ad85970b5614345bf46aba016022c6bd82b90112345416d805518fa409c7fe8d3503f6355c5f380b7199a066c8128ca5048a037c38686ab0dca04a40a981a31895355e04482b91af6409c7fe900b015a353c01d8d151a6a07ec81682db00aa1a0c340867f0c6618ac311826f0c16165c6b28cf50af60b042c28085048e1c2c35487a51aae357c2f689250baa296e1418a5a9aaf11642298d571ab615bc2d58ba0a04f402c0e68ccd017e02dc8138d5ea06319fc31b862b06d60f0a805c2b9205a022468a82db00aa19fc80580a503660744652806b013a1b54354870b1aca161412381f503f60a6c69a500b9af6022468a82b9206a3ff469a9037201640c281bc1fb05b6015481b8247207316146b250379f96329481682db00aa1c2c35486d5038202727fec67f1ff940d633f806b00da329469a8dbf05d240ce00e829aa06340b416d8055013a1b54354870b204a015433f82451f8a07d469a902f85d20a6a812c67f1f85402e812900b2053066c6664d7b8cfe35ec1e15025836a06dc6528fcb18f935ee0448d151fe63f2469a81fb183e0ae481682db00aa0d1c122870b0d521b546bd80690366073404e80b1199935ee8128d5f1a2a3fcc7e48d3503f60b6c02a8347048a1c2c35486d51af640a2816c47120572bbc6ad5029983e01a4239809d015e409e2118be6a04b34547f98fc91a6a07ec16d8055068e091438586a90daa307c03480b508da02740d98d7b9af63f2c0e08ca49af7071463e40898cfe0bb404481b3078d22f62f888b1117a173c45b408985724094044867f1f7e0f0c1b18d4f05ae01b461182a3016632042398053013a1b44351871b05fa17bc6bd502581123fcc7e48ffea0471b8c094502181b2037c7e08ca0a03f2bbc658501d80b2001409442ff85fe027280dc6c720071f4438e472188ea02aa044c08904c202241768fb3057219fc39081b303a607440e683c3068e098c64090031a9d4066809809ca0074034801500fa01e027280bc7bf0dc540565668ac50b9e2afa809c6e320231efc36a500397d6014c16880b919a232a4801815701be403e36b8f7902511c861768fd285ff1b6417f86af8d5e1c82806c06b00da3282044c2ed0cfe02241e3500b994a06f463e5009994206f463c500799f20a7c69c50058f9e1b7a044c2ed1f660ae40d981d303a207347ff806d05ae022467a8c71193a330405e84731fbe055c67c826917b5022615c82ed1f663ffc16b806d039a074c0d98089199a31f42399001200a2f9a7efc0531fbd40161348d4ea003014c01580b702ae3f7602c8da1813a0c666d086b881130ae41768fb31ffe07e40e681d103a606cc0538683058219fc14f83192002022405e80c11fba337c7ec8cdaa0030b5c03690010e361a8c36890039902014c239809ca0030b5c17e85f1190235d40298fdd1fb235c27ffcfbf1a711bc63d386f09fbb0b5c03684710b56245c14487150d4e1b4c04e80bd0a1a326a7d9c67f040e0a6a15ccfb305713efe33f831986b20f0a15cc2b906321a0c33f8fdd03663efc6758fe905823ff617483c69ff73df417c4fdd9a62)) (q (ReplayFast.packedGroup 6 0x7740949079a02e1be283ac15d18d91b3e3aa87370d9d41c610382e7053541be3bc86aca0d33f2c05385e50d2a326218cc31900b540ee01d81b0a0234044636816317a140460ad815917ad338e6488ce302ae2ff27f9c6030bc93eae25a85011f551ace359875e9f67192c337476b8fa61daa3e2c7c70f892dfe36c809c917332ac7e58c84916f3fa47f947598fa61d6241ac67f20e220d445b88b91f962dfc6a98c8500a641a466a80bd036e40ec05280a7202234ec14d8fb30042347422082cd1b0a01bc23782ff0bd617948378d94a0230b2c83a8d950bd2160c80885931a3941d62399074a0773f2c5bf8c8520d233540db80531aa61a1433f8197003a007c07181b120f234ec81d907b1b2a41d423384710882361283ac2cb00da02f483a507b88fe41de3408683015617940648612a077354c69d82cb00da02f405484411b0a41dc1778d1d202207ec2c182890bbe1c542f5903aa0ef354c69d82cb00da02f483b8d94a0f33f2c64281b7017a014c33f90610536020c05482c905d610f46ca8d8500de41de238907585fe41be2f78d90a0d32dfc7e58c8500a6354c33f81c9032e066c00e801f01c630946298069016600bc03886c70d8a1f443e786d30e2641a414d80a905920bac2208d951b0a11c40e2809ca0d330940348d531a760b2c14481fb03f2347467d82611ad9411e14d8d3a96ff3f2c5bf86370c561a0c1b7836904aa3ecc13082c111e522e645b8cab11722dfa7bdc7131ef60be25bfc67f208d22e645c8835194a22dc65582cf20e20d1c12a8c9f16fe0bac65e869515912dfe02a8ca1201a07ec5bf8fc4917320d483888b91f6623cc34182c104c232a2823d07b144922e633f8a251172326c82388b7193e20d46528cab20e218dc315907b06ce0ddc83480ad018207cc7a48cb2a0d341ec1a382cf00aa19fc17c871f0f7e1c2c7e282451aca328245cc8b7193e015441a8ca519560b3c83881b91171411e45b9069208e072c64d5069993e32ac31b862b0cfe31a41b7834d209341ec4dd50478366327c02a8835194a22dc65582cf20e222e605e880d153e2b242958fba916f20d4838867f20b20bdc8348ca52092327c02a82cd07860f1c7d68347014e07342c185e51936092c2f580bd1efd22a63858244906b41c433f906f20b241cc838906f0cfe0f0c838906f1fd2326c82c86230c6e18cc31586830cfe0f1c0e98c69208e0dac351826b04e20de45e98cbb0af6055c454883511720c342cf88b6a08f19fc82c83c703a631a40d98fe91936097c13390471f6632745e982b91942403423982d7200141be8379077195623cc83d8305061a18dc315907904b20d9c83a8cbaa0f317843548cbca0ef41bc31b862b1f9641dc132836f20f241ee4e683af159141e683b8d9120eb18cc311826b0d0615ec132862b11e62ad41868305158a166483a8abca0ef3f2c31b862b06d241bc4e68ac9075e35b283ac59708fe1792839c1d1078d41c61d3906f8cfe2892836c58320d70c042f585dea0d341640e88fd2a0cf2bbc6c250659b0a11c46ca50618cfe4182831c1d10795418614c8297003a02946df505f805a017282ec59b1ea9076605f809d03b212127e5c1cf1f95416e0138029184a0674629505985e20b8c17b505785e20f1a82ac45901091b7636e87d10d75414e65085ab19613d967b28bd2a0a3184c2f2504f86d6074c1e3504d88f202aa825c00700b9412617a82f7208f19fc1e182591f5941162378fc2987f30fc0a88c70a087074c1ad8144a07f40fc63481b518d940563e78712941f40545078c1aa0832bbc69e50358f7e1c2a816cc79188e2f8c813c1530251408605c80b31791405615682a319e13fd637c8d098f7e1af264ac0552059296e0ab81dc8d57014c04e9013025d0f1606c80df1fe90bde04483c51f860bdc04486ab206124a6060809c8d5701541e282f705721aac16880890d061a04319862b0d4624a4137860b0b2e2bbc6448bf51b5617bc2c288b102ae336c7f182e91a7a296c8134929878a1aac04482b90d061a04319862b0c16165c80a8d011a1232542f78585058233c452d8928a02b18cc31186830af6405413b4c958cfe325280acaef1b5617bc2c28ba30ade10846cb500995de32227facfc1193d3256174829b078e00840538440903702f405c8bd6878b0ae41e285ab01121a0c34086330c56182c2cb86a9957a40542e68ac88d4719fc1bb83c2878b325481a881b00aa0ae4238806f0d560b441e28fc920863fd466481b7013a1b54354870b0d462f8c1378d4719e216140fb82468d4701540db809d0daa1aa438586d10d461ae40ab8059000e351c2c282469feb0ae435582f700de11c440d9035192a0f1482190411f92408402a82d101121a0c340867f0c6618ac1e183771fea066c0cc8c1b188e0ab4678826f0c16165c6a38be30bde16140a988b09feb01bc8048ca10d4f027436986a70dde3fd2821cfc9015a02f406080b90166332469f8be3183607340ba803b010a126c0f950419f92410c0db900920823322821c05505a20bfc2f78d46a0833f240e88dbf01c6311c02a82d10cfe066c1e18c1b068e00bc03886c50d8e1a8c35387070e3a092c17e85c50b9a24ba1e2cc95206a206c02a82b908e201bc17b86ab05a21a0c14e8ff3078a0b041378d4717c617bc05c82ff036e40240cd8cc8878b) (q (ReplayFast.packedGroup 6 0x14345524249a16a09241e28157016e048c0d980512062018435c86bd0f9e1efc36f86f90256078c28e85230d46226a124d025049140660289018a16b075c091812d03a9428e684871ea1430a5c14e9000a10336840305047814a19fc0fa81fb208d41d605b902380a2018280ec49b0aa140660158058a003009c0384c1782ae02dc16689108def160c2f442819a96426c68642498d0a075c09681ad00a2055c0d98281212a1b7c3e786b90dca1e9c3868157016e06cc05380a500a2244402c82cd05a60b6c003802b216a092485585830bd2352a140c157016e04b40d980a512220b341698ca521563282096c1b3014e029433f81c9025a420437b8281198a4324688906105360a7401084411a4601bc0ab90c72146077483d86fb21421e9c62186cb033a01c460b4281814e02948418cf1218a0a02678c06d00de4102140d0830dee42040e481d1036601441408d3b199202dc0ab9001013a1b5467887bf000a408a800d083014e029416e87f51a9533c684081c9210633240ab80b706310a0684081c903a23f2c0d9805119e20a0483a815719a233546bf82d5004e027436887cf0d8a01c41519000850333c437b908103a206cc0288281000a416c09482d5203133c60e48057016e206c0578cf119990a060e48057050240740e88281219a06cc867c0511fb9433616a82cb1aa50a060e881b3014e0294028828119e20c6404e90cb85aa0b5c3fa8d948633014418c4d7f981e067461d4cf1830620d40e480a7014a02dc05d8cdf181e3f646bf8cda8503060c41a81b300a202bc84c82811fb91bde840812d039207440d980a7014a014433f8cf1214634746628157208a431c8648d1120c20a6c14e80210882348c03786f70fa21b1c0388c17215634541678fba8def1bdc0ee50c9825a431c8229081039233140ab81d11a3a428c0d9805100da0b547ee50c7804e00a460b819d188533c605380a519e2431623987f51f7143061519098a0fb0b746a5500184ca33326bfc5ab1fe633aa678ccf11afe40041308aef1ae140065778d009aff07446789067210641040368cf1210207240d982d5200241f2678d0832102060c41a81c903a206cc0378d7f0b5634ec66482dd1a7209848008cf09aff0d1c86090c50b2634341308d7ea18b029c052825d0bd207fc68650c180de420c84081c903a206cc05380a50fea36546758d4b05aa4002840c12d030620d47e58c75210631e45778c890b5632646b2c0a7014a1fd62c985e88b9314f4245412d839207447e581b3014a01443fa812d18da321405b82d920121724860809d0daa1efc38580a50cfe3f141228d6518f117267e581d1025a321416c81c918da02dc3fa86370c5608fc1b78183106a014463e87f120d104b60e480570b9204b480ec0b710363332096c7f503923f2c0d98051025a0b64488907502ae30ec0ce8c0f00d2279c38787792101279e052867f1f8a09146b28cc89223014480e87790e1e09140078007122117264f385c8a03b014436086e72039279e09682d90fea07240d980a500a202dc0578c0f033a42ac61d8cc902a6036c7e28f4b0251172609682d90fea06cc05380a500a217243d386d70e1a0914125800d0b0602742f487f388e63ee22e4c12d05b21fd47e581d10c6e18ac11f836f030620d40e481b3014e029402890c7218a279c3f990c9061a17945098ceb0b8a17243d2c7a50495432633f89bd20c2235c1418cc893cf1fd47e581d10c6e18ac11f836f0392029c05286850d021a54294851f19d617a42f286030a9a105c4f350c78fea3f2c0e886370c5608fc1b789c4825b1fd47e581d10c6e18ac11f836f039206cc028905b19aa02dc0ab80590d721af435f87cf0f7e1e9c36f86f9218a04b44fb852303bd431637d86e5036601440ab812d0a3a077a861c7a70e6542f6664909b19811fd685e8183106a07240e88fcb00a219fc6368c85016e0b6486190b720d21fd41d78814a0d33f2c0e88c85201206cc052867f013a3eec368829d0f9e418438d8c7906020a0c2f590691455430e7e5900903a2321416c81c918da02dc0c188350366029c05280512182027436887cf0d8a430c605802700e601c4221829d087a41846448c79088e16ac6468ff31931430e7e5900903a2321416c81c918da02dc0d98051014a430404e86d10f9e1ae40ce8c350052057402c50c180da01a463c90bfa156302a804c46f201142f60e481d1014a01441a6905b19aa02dc0ab80590d721aec3e787d10da21b1c85e8093059a0b4c6a98d3b20c242ac14e8071184942f60e881c919aa02dc0d9805115de361403790bb88de027285cc46f20cd42de6a9834d18f942d633f8cf51fde34d2859c2e50bd142c68588cbca137080484d50b18722352a39ec7bf0e7942be10082c2a15b038482150ab8cfe0ac414b50a9a0160272853c6d301393fae1c8809d1fd6061a7b6c09d09163db436850a585ca1822851c0b7015e33140cd8c16a143037406d8c9f1f9631d284fcd350722354a84ec3f3044d426e33f82af053141d60a99074a0233fd40ee4ce3a022338a84cc051015e01c402d90979a121b2284ac0df0251424e33f81d11fc942460368286a11f05840ad8c34a11b1a0c33f908b858e0b14844c2df0535421e33f9085874a2892841c67f20e1420636c809d20ff11bc83ecaef19b541ee02880b7036e) (ReplayFast.packedGroup 6 0x1447ef81cb039a43d486590f321ee0e4404e86d30fa21bbc57790e521f3143464450cba196420c69d87f520f943b683e90ec9fbf092484190f3025a43e40ea86a705720b5c87b900d036614345778cdb1912055c7ef50f9849243dc84190f3025a40340d9805103a643d41c882d5013a1b4c3e886ef030e00140968249210640340d990d580a2435287bc0a7014a431287acaef0a1a3612879c50d208143c62d58d84a1df037c63c50ed9a760b5c6ca50eb8d2a0eea874c15300b5439e02881570255439606f8186a1c70924841812d21c320d48298cbca1bf16ac21b507d85aa41f286ec68503593db629e8f6ca1b734243a8401385aa0e440088013031a10c4145507b82ae41ea86cc1572129435e14f8d3aa1931b4404e50019fb236126b2c39111b11aa686682cf1a751a9e6b28249825a06cc05380a500a209240e586a90bca17ac80086a7193e3314822806b016e027436887cf0e3643241808d14a19309240e586a7198a02dc0968c9f00d640040d98051208a027436887cf0e9a029c05286a90bca17ac30185c91a4d1a9e80080a7014a1aa42f485830492072c09681b300a219fc3538c9b016e41fc85a829b004207d42208fcd00de32c285ad00d194207ec7e6507f88de407a353d001014e029435485e90b06179412481cb0366014403586a7204a411c83f8fcca08f02e405d8ccd0c06337a812c0a50cfe07d40fd90248d4f01ac80080a7014a1aa42f485830bca06cc028867f016e2bbc82381f5001e07ec14d904108de1a9a823c5eb1f9a091c235846f0e0e368c3e786030e360c046ad50098722291a800c0a7014a1aa42f2824903a619fc80082d9059a0b4c69d8fc31aa5400605380a50d52179412481d30cfe347416a82cf1a2234547e1c30d052d1aa612481d30d523ee67dc82db05ba34727dccd3105b23652354d0090492074c09681b3014a014433f86a9197a36547dc806b013a1b443e786b91f86352c14d8201216a34327e1c12d197a01ac0d980511f72027436987d10dde0e447e8818a8d53402412481d320023f0c86b90c90d52347469183c58d2a0f12354c6a903a6029433f81f5208e0a6c34a83c51a791aa623981b300a201ac04e86d70f4e1dd436887cf0e36074c7e686a90b0611cc0d980a7014a19fc6c28d3b1aa6143414d829700420a7420e82fd09ca173429a46a98d2a01ac2398aa50d5214346ad50d78492074c239812d0366029433f8c9f195632946508695053620540fa86a89f874004239812d036601b47e18c9f194a07ec354500188e640240969001106a435c5779052a1af04b40d980a500a242ac6068069004e435604e90bd8da21f3c35c805ca00311cc80482490396074c0d980a500a219fc035809d0da21b5436b87cf0f7e1e9c35c870b0eea3f0c8649001198a335466d8cc9217a1a54286829b203214d400e89e7029e13941a38148a00311cc80481b300a201ac04e8fc321921b5c3d387750da21f3c362824903a6029433f90d70d2a43542868d3d052e42ac14e9001184d435e03580a50cfe34ec14b90ab053a400461250d58492072c0d985310a76350c09680a50d0a42ac0d650d187162932864c0a7014a19fc214844100420a6c8204fc388e640240d9805100d6027436b87a70e6609240e98aef036619fc85f8fc31b0942fe34a8391076d1a8e33f86a319a9402612481cb03a604b4052867f016e02e405780bb193633546758ccd181e337c8558fd919921a8e66d83910b5614345254249849204b40d980a500a219fc6348c7500d61a8c80490c918f20a6c01090d119320b6c86a8fcd017202bc85f8c7ca1ab029c31586350b06434e277841ca1a309240968c69014e19fc05290c918f231d414b90090d4601ac0d980510bd217942c190d11f9a0b341868c7c9f9b3f3412350c98492402463a86a3025a31a403581b3014e029402882d3219232642f485e50b06091c38787790db20274868c0b9017631f43018c8ca19309240968c690cfe2bbc6448fc38a1a0e362d5838c8d47029433f81f503f60a6c63c42498c6e18ac09186a304920eac1b78fc2877306cc387870b0ef21efc3738731025e0ee429486bc9f870d341d58123025a3f0c0ea50b580560172818c29d052d3f0e35e89d30a3e079c4e34249825a092465586a3208e048c0288fc32062365485a90b70172338a85ac0a7014a179433f8aef1b0a143450e8a9f061a0a5c47582831a7540c60968cab00d6411c09181b3014a014416d84730d5242dc81882470e1e1de436c809d15de02bc6c28c250a1a42ac54f85ab1a7540c62c28d908d530b6c02880b9013a1b4436a87cf0f7e1c6c3858301048e17ac2e285830d51338e16680a7014a17a42f285830bd6091c7be830084930294124812d1fc6338c64d5025853633223e9c00900b91ede3e987b70c3d3f0e82381b300a23f0c122870f0ef21b9c84a815b1b193f0e05380a50cfe0b3416982db1aa634ec6ca8fc3052d338e3518249014e029433f8fe307860d1c67182cd05a60b6c6668cc919d63f247e1c30d0bc9338e02881230366015c67190950dca1e9c38689e691531efc45446a38492331405281231fc6347431b862b06de04b464f80a70cfe1a8c688829b0042110469186df8a1a1af633f89c5154a0ebc50e46a3849233140528fe31a3a04b464f867f072228742868fc2878b)))) (q (q (ReplayFast.packedGroup 6 0xb8405550bd985622a469f50ab9a9622a4618505185de414283bc0611feb3fd40f146a780a21a9a522c05114891f4e02887d2a08f14dc2454fff853a0be2140c6d50f7e1c2c36887cf0d72352c8418d3107563ee400480510cfe0a0416f81f720320a6c122814f003a0d1c1a6814519313f9e17787f49b770d344884d97859e0b6468a4d958d021a0c17585e51aae184a6b2c0d10155298623b80aa91530b7c855485180123f9a24fc49f01551cce1a383ca8e270f4c0638464894b11d41dbc0d501550ae615c8d948717020c2324185804e01d2044caef0a1a0224823850d071634f404482c9030a36b43f981c100d601441c88695094a0b846ad80b9076e0272252c1850a1a36b434a838b1a7a0e4404482c90fe60704035800900a219fc69181fb094a027405b8cdb0e260d1c1a690f91ae205bc428814501c2369c0b08c588e2701441dd88a90e61129634a839103820ede36b87a70e660eda1c5c089059206142868dad0fe60704035805105d20b7c6c28d5b0d2a02e404e86d70f4e1ccc1db80890a1a0ba41c58d84811312940c2850d1b5a1fcc0e0806b0012014433f8a611a7a0b5c6cb8d651b0a0f2c1a38dbb013a1b5436b87bf0f4e1b8c385873301121c4a6ddc0b7017236ec66d4d65815603546b24d9788ee1292044cfff011129860c2850d1b5a1fcc0e0806b025a02e40578d5b2156309a252c1850a1a1fcc0e0806b00a2368c05d84a50592027436b87a70e66298469e8d97208f41646c24a619b4636b434086830cfe0ba416f8d850c1e356c34a85f1071629827ffc3631fd243e486c8cda94ab368c34286810cfe153466d853d14a91c4e16b80090cfe348c3898d8507960d1c7ff412d80a219fc841829b1a46080416d812c894b14346d180bb030a36b43f981c100d60024028867f094a34f416b809d0daa1b5c3df87a70e161ccc6cb90f507960d1c7ff8d2306b235c27ffc0511f89365e2868dad0e27070416b90be894b06142868dad0fe60704035800900a219fc841829b1a4600740fa820105b6340404e802b0da21b543e787bf0d721c2c02c8245029e0d1c0a283cb21f20d346c242498bbe17ac15082fe830b0924252850d030a01ac5778712981f02e40578c1e8e270bac17782e50592014469e8d5b1a4602e40fd841f1b2e00b402e86b90f9e1c4c15082868493129417890f5094a0bbc17282c9015214340e0806b04922bbc6074c13813a1b443e7874d090d303e0288da31ab6348c05d846b03f602747e686d10b061f3c2ef871b0bd60a8417e44a58a1a002433f8c0f182611e42f284a52179304e00486850d0611fc6098c0f21c536ee7f48d5a981f14340048c0f08f217943018d57094a02ac6b2cd5b1a7a1a0c33f80c9184e0b0c1518d649aaf1a0c33f8297053602ac1008ffe981f0024342868304920b54607847d182710f422080ab07a641dc2324c0f8a1a070403580511b4602ec235809d0daa1efc385847f0bd2160c3fa8d571a45092628681c100d609246dd90408493368c2358248830b061403580511826411c24090e505920b9417882eb181e34ec85c8d53015e009c15190a900e1439682384790012179487284a5894a10f2872cc1321c71434004867f217b0f1c6c250479826411c17890f4a08f1a0c823847d087a1a1422083d308ca00240559077818e41da823cc130a1a002433f90571b0940362c1900188fe17a2252c4a50155304e286818500d60024341867f072243cc84182eb052e0a6c0fa82011b76304c23b85e50156180c7ffc0c9058d36ee33f82eb05360084642c47d0881304e0288da31a4611fc05d846b05b229162f486a78b063f32124c0510cfe34f46d1908305d602ec12446a385d60a6a124c29b1a46080416c812d9a02027401590bc80130294053812d001202e405780bb049232946068cb31fb23fcc87142499ffe1a9c57786a3039a19fc6098a4b149a092434a90f084931a9c33f8c13014a029c12487f50d46072c64c8a451482139c6dd4c139ffe029405382490fea1a9c57786a3039a072c3158635072232146ca8d850b5613bc6098d8c9fff029405382490fea1a9c35181cd0396420c69d8c791a961a545228b4909ce350a522c6a3039618ac31a84ee8d4f002405780bb014e2bbc35181cd0396092484180a50c5619fc31a90f521e61a9c1c887f51fa23ffc34a84ef1b4e139c5224fff8d46029405382490fea3f4484190f3039a43d47efc3910cfe3efe2d58a24981f3624612850d20011a9e87c8c0b1fb23232351c009016e09243518fbf19a11a8e00480b7015e303c05d8cdf1fb209248418cc90d4e1a8c67546a7801202dc05380a5208e1792004c249014e02940048aef0fea438a004c12d0492420c80681b3014e02940288fdf0012072c0e690cb21ee027436987d10dde062487781890316037c1c88c848027004c86f40098492420c00486a7014a029c86582b905ae3ffa004c6a7049243dc7ef812d210640340d98051013a43947df81d3057243ec6688aef025a0924841900d0366014404e86d30fa21d0c36887cf0d723f7c64081570012437c6b8400980a2002402d50fb8492420c69c50e58da61f443a186ef201a06cc0c58189002243941c88d9515de437c6c250e58dae1e9c3ba8d3b1992352c34a85310a76350a36dc6db01393f7e0968249210640340d980a7014a) (q (ReplayFast.packedGroup 6 0xe440448013208a1af404480990136062e0358051068e3f1438787790de6062a3d4c0130f521fca6abc37706cd351e5778da28f53004c09680090e8611bc820474388ce3652140cd5f1a6a0bac6ab4013825a004c17b90570027004c096808900d601440e087a921061aa404e86d30fa21bbc3a182811a8e3f9415c8aef1b0a439486f4fe5838241426a3c281002604b43d4908301121a043418d4b1a761a543058d47171b17bc5c64281850207040358051002604b43d490830d52027436987d10dde40ac82f8fe51b11417e044905180d643da815d0831a7e3f9623c8fe6949b18cc31585968f5307043d48a4c9b070a6414e82fe8f530704096806b00a21ea4866809d0da21f3c35c8fe52056107c82f8d82a05701ac028809d0da61f44377808921ed3f9614081c100d6014409687a9219a027436887cf0e3611fc0098d2703f61a9c83547a988fe04b400487a91b2a34ea3d4c1c108fe004c09682cf1fc9004e096801305ee415c009c12d011201ac0288d53037e1ea46b482dd013a1b4c3e886ef0e2a1d0c81590512106004c69a50519aa635a404486810d061a543058b890c6618ac6b2cb8d0b8a165c5c147a9825a0a046af84791fce0a040968d5f08f2354c0df808900d600240288d97013a1b4c3e886ef1b2a427c0c5428188d60a0221ac391069a26e2140c12d086a0bdc240812d0d021a0c21a860f01120a043d481c1086a29367dc806b00a2027436887cf0d7201740358051013a1b4c3e886ef011200140c447a9a10643b452681bf0f51293615c8d3b0be22bbc6b247a980d6014404e86d30fa21bbc36887cf0d72420c21a8089030643448588a4c8a6317c434a8b8c8503120409686810d0610d430780891aa635a45778d5b0d2a41440df806b00a20b7404e86d90ef21ea436b87a70eea1b4c3e887430da21f3c35c80890d2a14c42eb8483050141465c485c5171910d682b8481025a10d423f9050886b070424090c508fe04b4044806b001201448368d1d15de36541668d851a7602740fd86d30d4e1f442f485df0dde1d0c05085eb05fe0a74151829f184a33ec0228085088610d4141818aa0db120409686810d06184c836478d8b0e1edc3c64fe59fca00246ca506d80d6014424090c5059e027436987d10dde1b443e786b920da1204862847f0bca0bac7f250c5825a01ac00486810d06354c0df847f1b2a3f9c69a8d151b2e07ec35386130bbd41b61c88a4ca0a31a0434190509fcb01ac028809d0da21f3c38d8d1120da441a6b2cd850b562e12526c08900d601447f243b7971a2e142e78b80825b04b417083b708ce43121dbc12d05c2002433f83c7149a04b417090830112002486c87f5076e359487843b7876e36226b2d0cb1ac943c61db8d3ea1b33f4c80490a1219719fc87d500988fe11dc6da4fd388ee34fa6b2c0ab01aa36d2526c12d05c200248788a4d037e359486c4a4d9fa601ac02890f1025a0b84865809d2106022433f9009149a43f2804d0f11fce04b2526d0f1025a0b840048d650dae1e9c3ba812d2106022433f90090d2a293429883910a7a3322878d0f11fa704b400482e11fa52d0e5c48b6f0a462d0a520c67f149a291c2918a40a1e30704096908308fe022433f90f121fb34ec15c8aef071b0e346c250f1825a420c23f90ed00d6014404e808921fa434633f90d09fcb0634002805c825b002433f8fe502591e963d2809c8a6b0b4c7e2412d825a14d46c480d50112002433f90f11fe60ae45778d8501560b7c1c68d3a9fe70b947f950f1825a14d4850c4771b1114d609685350fe6119c17285e515de180c2378da2948b058c0ef4535837e01ac028812d214229147dc809d0dae1e9c3ba80890cfe43c429a90fb87221a545264d4381aa10ca29ac1bf0112002434a85350a6243ec05582df011218ac3408d431f2613dc5c750fb83061a1406380d10359291600482e50bca180c8828d271a7e0b640fd8a44a14306fc096808900d6014433f80a908fe3ee404e86d10f9e1b1423b8db50d2a29341c88d3f214242f2878c1bf00d6014404e86d30fa21bbc04490fa8fa70344219c2df01550a063e98432825b0224035805121fe11ac0968d1d03822bbc6c282811f720ae404e86d10da61f3c3e886b90e861f4c880428180120b942f285e9220a160c69d82d3220d04b687f910b1f7201ac0df8051013a1b4c3e886ef037e022403590f121ee2bbc36b87a70eea1b4c3e88743037e0224035800905021a5429885391a860b7c09691050866120c5c6510b837e0224035800900a219fc17285e50bd217ac2c191052216344416a8391013a293436884170f9e29043a685230915442e0df910980d60b64883c051013a1b443e786b900ba001c7e651058cfe0a5c881c30f015543fe044806b00a2119c87f81c115de11fc6c28fb90572027436987d10dde1d0c8729101a1be10cc69d84471152309287fc46700d601440df847f1f7243fc04e50d18d2a434287fc48101121a0434190fd0d2a2e2420a8b830b8a18245c650fd8da61f4437781bf011201ac87dc28121ef0e440c545358d2a14d2878c6d10f9e1ae43e9500989021a04342854d011219fc67582810a7a4022877cc25115234ea872c011031141965779064a1c70274809812aa0af002433f9056a1b3060c33f81b5207e33541b183ca93770d342d589baa17f) (ReplayFast.packedGroup 6 0x92445c81c5011209246a98013117232ac33f8009032e038c6298153071a325435c87cf0da20b340378051217509265778248863317c42434249802620d412486e521063f4c7e58ff304921b948418fd30cfe00240cb80e301120e347e5907d00a21c4c6448c591a7a00a40a9806d06321fcc04e471384921b948418fd30cfe00240cb80e301120e347e5907d00a201bc85d8013106a420c25280510da21f3c35c87130b56214462347138da21f3c35c805110a2319a372c1c7011209247dc8c250cfe00240cb80e3071a3f2c38982491f72022461286e508de4184037867f0012065c07180d9071a3f2c028809d0daa1efc3718c2b00de014414e8fba9857014463e8c4b18623452372c67f0012065c07180d91f96402c3724c25802632f47e98ca51962327c0378471038e02e4009883500a219fc04e86d10daa1f3c3df86b90e163094634834d0f4a09142e281f51b05309605c8013184a038461b8c9502c232da612c01300a2309480c8059193a0094016820100460f446574c25801201440a78145068e412c12244a59a8e3262124c47f1fce11fc04480090cfe09247e5819701c6309417584a50122070c0dc8c7d186a31e4636802903363244605908f21811aa625386128d4f10bc35e44a5811211fc1248fcb00120e3433f819701c630941758d9700a2129468890c718ea310c0368153208a3f72252c08908fe09247e58009071a19fc0cb80e3184a0bac00f8d97094a30ac35386a8985718ac31a90d28d4f07ec036846f0d4d309600486810d06179405586130d0a303a252cc47094a31e2124cd97002632c464f80130012365465081fb00de329405c8051038e41fc3538248981f034c06481b08e27348c354cc8918b212961a6815312210e3605b80b92052303a140d0cd0d5234d20c5c539196d022600988350012014433f8281031632ac45c82b9032e416c00f80e318a6054c044806d05ae16ac6c2844108ce11d461281c51fb902260c5808905be34ea0c5c28100121a14341818b071a420c1708c2b094a3f4c240843d08821c4c85f438d95de0a047dc818b001218dc31590091f9630ac1b7838c8dcb014464c8d4b1a62070c1a68fd720250e3616f867f0012065c07180d91f96004c41a8051038e0e3480590411a46322462c81fb0d2a0d340a989bd02520a0c37288d70f4e0c1c3868a130b8a0932805c67f0012065c07180d91f96004c41a805100de11c42d58d11188e31e40a9834d02521b943d386d7013a02dc0578cc90336306a1c6c1c70cfe00240cb80e301b23f2c0288d4b202601b43f986e50f4e1b5c1c6809ca013002433f8fd305be0a5c7f1c30b01550e3605b80af071930ae342867f18553f4e00990e08317004c41a8fe30316420c8048fd30b562bbc23b8da2894b004c41a8009196632f425290528317004c7f181c701520a04004867f1f72402c7e58197003a0364071829b15de062c23b8c24a01711dc6594fe381520a04004867f038e409c841907d20163f2c0cb801d082a3f8a813c1c705023ee405d80a9001219fc8058fcb032e007406c80e305362bbc0c5c467002620d4028818b00da027436a87bf0dc6404c2d58d23191230c462c501380a232646338c311a61062e23380a900a2015c0c58d1118f201bc1a6809d202640b2805c0bb08ce02a4009883500a219fc65e8aef20a632c484d88a9052e01bc64e8c0d053a02740158447201601d27f9c1c3193232246a3c5ab18f130c61a69026871b33ac0cd8c308503004c00486850cfe0b941c682f705ca004c00486850cfe11fc6a3847f1fe611ac1404ff385ca3fcc2f2428185ca11fc2f285e90b060a0417b8c250026002402886370c5644140e386bd06de3f2c64f82d921693fce0048311217d3f8e31b862b04ba09941b44d6585b23442140c2e500260024342867f05020e36655819701c611fc1c6428185ee0b9400980090d0a19fc23f82811a8f32cc615c19701c60e361c680aa850311fc7f382f7184a11fc57782e50bca17a42c1828105aa01b402881c708d6027436887cf0e9a30ac8838d22985717ac17b8c25002620d42158486984b004c05b80af0176337c615819b1965214601490e885030bdc00980090d0a19fc14090831942065c071847f217e0e3606380d103610bde23c8ff28113004c004867f1956022469d428185020b94004847f0bd217942c19105208234fc688806f08d20b640e39106850302bc05d90bc8317004c004867f196234f4044d033032d004e00980b7017202240c58ccd05ee0bc47f1418b90a202266a38089002602e405780bb03160a0433f8d65184a0ae47ec838c9acb19fc0448fe51a8f022400980b90316351c6a98d691a6a420c34a8d151aca40e45c14d65802602e46a3818b1a6a420c5264d478012022400980b9015e02ec0c5828121de351c84182e108ee43c26a3c013015e062c8558009011202b4319862b1a8e1a545c480ab061235926a3c089002602e405780bb031611dc140c67f1abe36246da90bd0722292c2d58d46831740ac23c8ff3002602e40448d530d7a002481584791fe6004c05d80b90502354c1c88089015a02ac1778d15011602340c5502b802602ec05c80ad0012357c3d4c2e5025b11fc0554013825a004c17b90570027022433f87a900263f961c88a1c8027004c832801308ce3f9c00990b90f52))) (q (ReplayFast.packedGroup 6 0x2f7c5e88055048e037c1a683b88dbf092433f82eb053607d414b829d0026365c0df806b0dbe348c6ad8cdb00aa02f47dd8ce30e851b7e34080130d060924175867f053607d436f80a70bca1b94143800917be206c02a8ce28dcb00243408683050e2f9a36fc68305d619fc14b829b04020b1c14e87431b2e06fc03586df0dca030c09646e580122f7c40d80551f751b7e00486850d022f9c66680c30a1a02ac23c854d0dca357a143c4230c2509260098d97037e01ac1248d231a7a01540fd839111f60a1c0048bf50722348c02a8d5b1b2e06fc03586df0fa21b4c37784231b451bbe060846b01391b7e03586ef03461b7c62c42879a7a356c341867f0586309c15180b311ba0a1c47187150fa21b4c295809c91f734f41c8867f143a28ac34286810a3e152c50f424991f609224ddc42508c526e636b809c91f7108c004867f17c63d947f24249849234441c8867f0a1a2872124c013049223ec4dc492988d224a247dc8fb0076032c34286830a1a275413782c1137523ee34286830cfe0b0c23088fb0722275c4de8d5f0546143446e49d78d060b0c33f8c1f0a1a2374507826f13ab18dc31583670d7926f633f84470a1a28b247dc683058618dc315867f1a6a306c69f850d088e23ec5168adf141e0ebc137836713a926e600982491b2e437402a81bf00d626e41c881fb13ae1b4c3e88715050e0a744de49d793ae357c66f80bd2175275e234809d018202fc66649bd8076030c3428683137727cc04249b98d021a142a68cc91a7e1434372c53d153109266cb81bf00d600245ef8bf917c62f9c02a80c108d20e440fd809d0da61f443778715050e0a8c5e4824903462f3436fc0dd030d09261c889bc802718dc315867f0c6a004c05281b3049232ac6588c9f00de015416c86df21c232f484d88a9052e11c464e8c0d053a00c437284350162326c34a81cb06de31a465b84ef069a139c4f846e580122f4c2248447195e109465946df993e0b6402a8cb100de06cc05380a50cfe0bdc2f48cb30b0611a437288a9053630340fa86de8dcb32c417b8cb308d2029405385e90b06327c0048bd3036618dc3198635137202d405f8c0d193600ec0e586e493730b6402a90b4849309244dc46e5834609b407984110422008a36fc0b51f990926124800917ea09c46b842498c6e18ac36f86e50026072c4dd842300121a146028f65219609245f149bb8026072c37286851376281c12489d70a1a432c6184a078c6e18ac61549bb8d021a142a68009180a3d945fc8bd70d2a14f45b946e580d6004c0d980a7014a0bdc2f485e50b0617ac4dd8d2300aa0b643728c8901be0d34503839103f6093438787790de6061a503c67f1f8634f2372cda30366072c66d86e513eb11ac7b649bb8c6e18ac4dd86df86de1b7a4f9c42108b926ee00980a7014a179433f8fc313761b7a4ebc6810d0a153433f8d3f199243cc29e89f316e60ebc52349bd8d021a142a680090cfe3d945fc8bd70a7a291a4ddc01305ee1a0434281cb0a9a18dc315814306ce09c40048f6517c60e4452049b98012292a124c8a90359004e1248009002509264de824905be0024340868313722fbc15c80cd015627dc52690f5214218246c885ed076d26e603589bd0cfe092416f8297053a22a484d827f0c6e18ac3408683037e27dc4dc89f506de293430489bb1b56348c6d68da30bda161434a8bbc93771a0434186090d0a11844dd8a0713ae14341a683b71a4e17b469649d793ae28342e785c51425281e698834d1b6a42ac7e8844713a926e600489b917e927de06a8a6093eb092433f82df0536007445486850c6e18ac4fb49b9801230142388bdf00aa26e24ebc9f5140e10ac4eb49f784e20d9c0a28169035d26f6124847f05be44142f249bb8d061a14230867f21f232346058447145a2b7c1d789d4937300245ef8bf917b62f2416c8031088e02d421ad0a900e909260048249086a43844fb8a4b0c6e18ac1b7867f072226e46918c891b5a0d3434a89bc937318dc315836f072226ec4dc867f14aa0d341388c8093730e4433f850d1371292e5258bee94ab3efc69849bb801219fc5ef8bd1137630124fbc43521c218dc315824906de34ec6888c791a960d3487987138d2a27da21ac00905ca3094124871308fe0b944288434949709c46b644358c6e18ac1b780090cfe2f7c5e88bef1eca10d2389c2e500122ff45f142498d0a1a04124871321c2292c0668a5502da07cc211854694ab092438990e1149629546c290f5057216ac2118cd50d0a1a042a68d890a7a2dba52ad0e1072230dc7ef86950846295261bcfd1084630c63428681186130d618480aa986315346da867f0722432c523853d19d5292e004867f17de2fd460283910b563d94525471385ca1c4c068812c985709c41b3471385ca00243898c2597a62ff6066812c8e27092423f82e500121c4c4288f648e270bdc34086850a9a0b94004871307222fbc428c0cd01551c4e17b82e5001219fc52380ab019a2ff429c8bf88dcb368c05f8cda871b00245eb80bf17f109260048be304e234e2044c08905aa0b4c68e40899aca34ea009cbd304e232a2004c01320b219fc00483c7002709248338013049222e4655867f0012065c0718c5302a602241c6905b106a01bc3728d1d210634ec14085ab05721c4c0e290ce8e27119c7f346e58026) (q (ReplayFast.packedGroup 6 0xb3405e81f703ba36fc05280a721723f342c185850bd20ae20eec1f7059a01bc0c1883501b2038c629803503ba3f34123842d0dad07760378585057211fc21187431b1107667e584890c6e18ac1b7806f030620d46cb86bd085e10c421586d303861b4405281dd199a3314660834d204a279c38787790db21ab404e80b31afe036c0ec41dd8386365c7e58489076e06740ee43b7876e0ee440d8a0f1f75206e60f8cf51a6a0a9c01884348da33f2c2448d970da619fc0cb80d901c61b446628cc118760d340fb8035048a1b5e00a906f0e1d1b4633f819701c6070c6cb8fcb0912077636b80bd013a3eec368829d0f9e418437a81dd02a230fc14f8c468daf122468a8c4b19ea42dc0fb8faf0fe51b4e7e58c6d18fa31c40dc80bd1f760a7414f906118f11a9e0378183106a3f2c00486370c562fbc5f38bd10d8e0b3c02981c310361b5c8309083053a0dbc3538fba8d8f01bc0cc819b1f9600245f38bd120422f245e682cf00a6070c01788dd00e21b1c3e886d321752376004829d054641845f144a5a106202c0c584a48daf3f2c0048be710362f445eb81c311ba2f340a880091f962f44029806f03ba1bec3d386d7217523760048be317ce1a0c33f819d17920b0c151838911b11fce06d815102510226004808904ca099c5f542f7803e102a0ecc035002902260098fcb001218dc315836f0112292c33f81c9032e00743f980d10336060c41a8fcb05ee0e343d484230d0a1a0c23081d885ef09c417b47f38cfe4222389c7130d7914c62988c80871b00245f542f78d7a0024342868317be2fd45e88be3069a10ac2d589bf180a0bdc23040898012292c00981831f9618dc315836f106a1a14311867f071a1d4c138826d067a022445482df053600740d888e30d0a1a0c23087f28eef1ddc35e408980263f2c31b862b06de0e34138826d11ba0222471c0670d0a188c31a842509b6048246ec42307191d4e01e875283b307646b847538d0a40ea0ecc6bd094a10ac4df834d1a2216ac698408980263f2c31b862b06de02246b886330c6e084435e8fcb0912060c41a86850d0601bc2178431085634e464081c30a6226fc230845d033a00ec68c81fb1f8a1c3c3bc86d90d5a1d4c46e83ef0046036400a81d9187600d466041d983b235d246ec6d90dce027409480db187602fc62e47f38d7a35c43bbc42b190214c44df4713885626fa298c34d1a311226029805518e90e360c188351f9600245ef8bf517ae2f4402a82d900de06e41a68287180a11c42d58be320c2426c454829d17b62f240588031086a10ac389428780de0154004867f05ca0bdc5fc838d08d2027436a87bf0e160a1c12681f503f60a6c5f1428785ca4032009c00900260a1c5e9826919510a1e00980090912004c84186830a621ddc143826904c60b046b883910cfe353c28688dd053e33e2143c777072214c4009908300121fcc143826117d50a1e0048be70d0619fc5ed82c1050d1fce0048f648eef004c841800917c609a469c45318026099c29846ef839602aa372c021081514c6004826517d512265f782691ad90f1609980f2876f02f40588c1e83c31114570418b88fe3f9a009c3b703c2327c02a8cb100de004c6558d97038e0f1465e8695031632a465e8ca500122f4c31186330d021a0c1378425193a182c65d857b195e17bc2b78bb0831732f4658806f194a20d434086830c1e32cc29880c10dde17c421586d10f9e1d340c58488878b0f14004842317a50f1683f8cab038e327c02a8d97194a00245e986810d0632cc06086ef0da21f3c3a68ca902ea09bc64e8613197607dc2f98fcd078a160c05285e0876f004c0f08cab193e365c6528c9b017a32c403781b900aa41fc04e86d10f9e1d3438d83b7060217ac3728cbd0bde32ea372c05508f217942ef82eb0b0642d21dbcc9b017a32c441a86850d0232cc2a6853d153210ac24485f31975078600981e11b0a1b941db474383ee030423482cd00aa24a47e686d10b061f3c2ef85e90e3617ac17590d705f91b9668e806b038211bc6b6800917de108c6a9800917de09bc67d81f7059a015434086831b1203047e685830dca0bac30985e08dcb354c0608cfb1a760a7c37282fe876f143415c8d530c6618ac34086830c16165c6c885ef076d1bce17585e88dcb17cc6c843c58196411c0f942498be6122a0f0c249002607846d686951b5a356c69186330c561a0434186e483c3078412480130de618cc31586810d060f12379cd97037e01ac00486370c56301469880cb00aa1fcc28689d50d7a05d4137834706de34340e581f703e6091429b870f0ef21bcc3bb81890a5e036427281468dcb182c2cb8dab0bde16145de43c58c16165c2868695076e2e242e28b82850f0a7c46e41e1802609246cb82871a46356c66d8055017a336c0df806b0fe6027436887cf0dea078429d8da6850f004c12486e50026092414388e30e860f1469848e38d021a0c675850d0d2a182c5c68ce68e870f1405e80551b2e06fc03587f30a1a02744ea86bd0daa0d1c3df870b04de09140fb8d0c850f00246028f65050d1b961e28d688dbf015412343b98d0619fc7f88296850f1a54552424980261a0c33f824905d60a5c14d8201058e1b7c062812d0d06004c12482eb0cfe0a6c36f81f51b2e18dc3158681014e072c2f485e506de160c14381cb0012) (ReplayFast.packedGroup 6 0x10f422083d31ee52fe60168bf5817201725f7c24707692fae0598449006601d25f3c51503612f8e23c85e297bf16fc231454f814602842f245498a9e1a2c2a44bdb837201625ebc1c3069a04a2144c29f03f20a225e9c1cb03e52f460e681f2979b139c0974bc98c060c4a5c6c58d0b2218fa5b9c5190d252dbe171831287b70f741ed863e95c301b416a8fea94ab1ec436f4281869a0a047a58244949b001402f4a4b897a136a523c1f720321ec41224a41863a0cf2516c46b0e91283e0e980aa941b009c2258a0780b627ce84b807293cf1b0c303c6fb0915181630386050d25275e057802700b527561e383c9064a0e82397c4bd0e5d26f6070814c8913074c24445d5859a16142f785d4937711cc7994929889601ca47dc53f03bd238e050809f07910af615e869291bb14ec27381df20f204aa45cc2cd0b0a17bc7bf86de9153007411e4835820e087c011481b899e03fa3f9c443090d1f5e1e8841c8fa30a8c01380708f9f13943e3c58308391efe101823c8f7b01743d885348f7700ac02e47b99faa1b0481147b58c8e19041c147b385e2179a3d5c47708391e9e2aa8f548f4b07cc28a81ae85130b2c81e828887830e141e047a38d72408a3cfc0c920a910d6036829f03f210d23ccc3d707aa18fa3cbc1c10e911e5602d87e50d891e4e17883c88e2f02e4165802b053e07e4144877f0e2d1e4634c8f708f1f0db40a3478b80e21dfc364478782ae1b123c2cfd50d8201721b6c66906cd0d961b2863106d91c6638c90c307691dfe684805c80c30144030403580aa00d2216c051085910d616584348efb01547e6477b80aa1e9218cc0c10631077602a81dc8b9311ac2e44779859e0c023bbc06921311dd633f8f848ee306dc8734765836e305a0c2c06903090176028805c80bf014402f405b80a2016a0c3c06b030d091602a824480eb01a403a407980d201e2144c06d051106260358188831b01ac0c6407180d201c2126c0550499092e02a824a825f014c097412b80a604aa094c053025101ce034807280ef01a403b428b80da0a2a21bc06f086d0ede32083b68ebf1f1c3dc47558f8e1e3a3a9c7c70f091d2e3df87928e071efc38147498f9e4322350c7cf0d411d1e3e787a28e871dfc3be47418efe1dc239dc77f0ebd1cde3bf874a8e6b1ecc3cf47318f661e4238ac7b30e911c4e3d987868d4b1f5c352470f8fae1e62385c7d70f151c1e39b87aa8e0b1cdc3cb47018e6e1dea37dc7370ea91bb639b87408dc71de43ca46d98ef21c1236bc7a70ee91b563d387648da71e9c37d40158fa20052368c7d10e751b363e887008c3f1ef430f46c78f76187a352c7b50c3d005635280148d431a8400a4059816e014402c453580aa14d2362c0df00a63ec235ec65f1f2519f6320867c8d5b19047ba457b8c8615ea1a0c64706810d0e3238342873b19fc1ce44dd8c8a13722bcc6430af1160632185808afb190c2be457f8c8615fa271c64509c5137e32284de89b7191426d44e18c8a138219fc647067d0d163238344867b191c19e467b8c8219ea33cc6410cf10e8e33f83a2873f19fc1cf439b8cfe0e6a044c42901111a9e0b590ac8cef197c7d142058c8e0812298c00917e912960048c0089130bc482644359ef60a22218c1cb02de051202cd01100b110be0e581671f6d10b629f90768777116c7b343b98b7e0b021dbc6610ced0e3616780bd05f10a1e8018714850306fc02a834d2129018605c8060848f1de439a41dd85b206fc1c88fc507761c2c3df87308113004c84980130cfe0f0c00982e30c6e18ac33f8089209d02c639b8746811309c4044409d893a1172044c347011200247b28a9e811302240098fe91f8e40fc037809d213622a47e4829d04e200245e98bd71eca2f6c5e480df006202c403881890d8a07663e786ec813b004c7f48fc7207e09c40048bdf17c60b4c2d58287180902260098fc7001209c45e8401383ba004c6b840359f8a0a0c7fd4013802607746b64013813a004c0cc819b00de060c31b862b1f9607741b4883501121b1c35e842f0856076484182811902014c0e1824704c6283c67c8c4f184600d40598434848f02240ee8d4e83b3004c0c186370c563f2c0ee8369106a022404e86c703361a14341853107721c4a04ec1dd1ada004c04481dd071a01bc0c186370c563f2c1b488350d7a10bc04e908304c60a040ec82811a9e33440e18053017a401c7dd41d980de3f2c25286d2813b004c0c186370c563f2c0ee8369106a022435e842f071a01bc33f84890a62365c3bb81d9048e02940d983b71a9e10b46688fef0cfe02f47dd809d136e1b5414187bf188e1b8c3f9442d80261a14341819d077326ec23043b79f9631b463e80bd20d1091e7e58183106a1ddc3a986850c4618dc31986830cfe065c00e80e303620cfc041823d07f615e20eec08900263f2c00481dd17ea36146ad8c8904d209bc6cb80531a4634041a681f7048a1c3c3bc86cd048e066c61382b980d202cc156803100e1091e009808903ba00245fa82691a4609bc68081f71b0a365c7e58c8900a60d3412287070f9e1c6c31b862b06de356c0c188350cfe336c05e89b705f20a0c14e90611a7907767e586230c6e18ac353826904de0dbc0ee817503320d0c311862b0d0219dc1c141dd9f961224353806f0306076445c8d1d19aa354c6c88cfb036e))))) (q (q (q (ReplayFast.packedGroup 6 0x44343f387e32202021c04a809300de01a4036829d0b7a16e415d82b710423b6461887a105fa1cdc391844f0df6122c29c8ee0a21b1fb4411910108864434051843ca21b4404221910d010a006c21f510d8b72203a3f3c3a90fcd442e05080a3052a008421d482785d602aa3f3c8270b721f9a411c8230fd91f8e1d487e29047208c4065105a1fa440e3598f40984b193c7d490fc90474404037806907521f8c2de88230f421cdc612844f0902440a411c06f00da30c42d88822a207200c34886890a8d1fa61d487e8a2030ea43f185bf0ff143fe1928366a1fb03f47e650fb8c5e3e4a87ccc2b0ce143de0ae802917b543d618f839c937b052c4de8180a1e70a7c1c650f188fa43be17585e28c2307ec30850ed874a20ea875c3e50ae943a627990e7896613a2872c51109b9438e32c864f0caa2efa439c8ab10e60f944404777804e1dda870c63f0f32437e2b480229f17081c7c550dd81e2065a86cc0390ade0fa282fc0e9208514c628a869d0a61414600d83d320a20c7482f45e183fe09722efc5df0152178286bc6cd0e11434e27a84f909f62c7281fc64d0aaa40fc33750d1a12e19ba866c69b0d25432e28b84e0a19312d426850c7868e302a7c4c2ad03ee0b3486386c90e0640d47c4824506620d1c1c150c7855a01c2862c1c3211d42ee0db80b72175430628c8c88a17b18e427050bb82ae3fd67fa805aa1731ae402d50b7855a01d285ac7c90ce542c60fb8244a15b17342c350ab8c9e19c2854c1fb0ef942862c29062a06f0b4c81b509f8d9a1c72298c5b90d2502260448530a1373fd480c50998cda425e35287c0a12b15842bd50938c8e3d72847c2d91b750e2e2df838aa11307dc8344fb1837a3ec2841c5b50af141fe2aa8570a0fb03f426b5079a1460bf283bc1511ba938ee71d815702ba38ba71dce3b02a639a2837c24d1e9604ba6eccdd902a2372a836c15702ba38ca835c0fd19d541a6166877ca0cf18e431e8210a0cb0c941ce506383ee0b6c36f505f98ea04823bfc4850efe1d4282dc01b0042172c26f5059814602842f4505787a610e20c6c50d031941560e382dd21d5414e0de80df025d4146261904f87c218fa825c167028d1846169824c8c1b18343448610a08f3d242a350458e6a1dba820c14706dd40fe3e187830ae140f633f8692a077193433650398cd218fa3d5c7ab084d40ce331902d86f219e230dc61b066d40ae2ab8570a05319a4277454d8a2a1532813c3731f4940960e68d5aa043192c336501b8ac215e2809c5c7196f155c65b85aca01b0c8c0858342a01717142ac85aca01316fc04182c2a00f0fcc2018022a0070dec033817c85ef005c17b4ffb8ea61eba7f9c229057d295652a805c9fe3019c0bf4fef87ca187e30f8feb8e7613427f3c51b08c13f961d78f469fbf155c2b94fdb8c760d0a7ebc6511f553f4e21585ac9fa312d42694f998cba3e627e6c4b309ea134a3e6c42b0b651ad61a886b50f993f26013805b212e06127e3c7e502513f163438681041b0834107863e9f871a1c340832b1f7f18fc10783a09f7303542574fb181be351a7d7c06f08de1d227c6c2d9038e35ea7c4c1f7042d3e1632986969eff03446a5429385be0abc10082929ef7167c2bb8d979ea619ba6c4cd890706365c0e683c31ef602a41e44f7b839a356c1d0819903260d0c117821f1eeb103c0114c178a2a12f460b45758aae15d27b6cf3b04ed3d9622384451c1d36d661585ae9b5b17dc6d5c6b10f91369e3e1875909a5368e3ad879c9b2f0c7c1e14d958aaa15644ff4d89839a36226c8ce1502b637f26c4c1f31b0b1a6c1db4d8381a603147094d7f853e42426bac5ab051135c6013844700e535b602481209ad3164c12e4d658d363e4a6afc1bd01be061a40dc0371035356e17480aa9aa71afc02d46dd899e1b7402d4d4f81b6037c6ff46dd8dba03fa6a5c1cd0155351e02990e29a7f01340114d3b8ace34e6333863e850f0b2c17c8287212134d680d82fc9a63073c074814c9a5b0e5c7c643758cc60dd433c4d278b5e348e1d5827f0735347615d80c70109345628d808303613446291894e9a1b148c50d437f8cc20dfc5158a1b0a46340450f437f86fe0e94330895f129e148c4a98d018d3633ee28a8cf983da152a1bfc63106fd33d62aa857299d712cc27884d299cf15547ed4ce38a2a152a66fc1990a950dfe1bf8cdb821e0cfa66ac22906793346087837b067d333628c84dc9993144426d4cc58c963eaa660c5c70d2d32f626d86390af132ee17483c8996f15c4659c7530f3932c604182c6995f16d43094cab81920212654cf930c5a15ea652c7590f0615c430c84d099431d642684c9f846e0d0a64ec31f0685326e334836899330ffc2714c958d3a1a4a648c0670301323634e84a70aa1322625e84dc990310142bf4c7d8cd204ec1b445b18b8e16c263cc3ff1f1131d628c84da98e3019c2134c6d8f8619c2634c11b09c1319e2b285630045317627e84d309a203d41f181b108ca075c240854098b30c1c8814c5383de079c0554c4b823a0d0a623c11109b9310e118833c987f0c7c1cd4c3b85d630de1008294984b01bc0348c24986301bc0368c1e98571f143ce4c258906113a611c7c50ce112b625680aa983f155c2d94c17823a1372606c4b50a1d302e174839720c5301603784710e91300606280aa97fb) (ReplayFast.packedGroup 6 0x310e18f8c42a13b0c7c11d92190b6a46a4841909d0af5310e1be8c42a13b064c84e526f846215f2936c4c30c7d49ae2e391fea4d310a422e52678306490a11dc11904760d0a932d24524c7011c0d7526186f219ea92fc42b201532ee1d08cbb07394976201857ca4b717145cc525985be0e6a92ad23d24aa254292bd1fd1b56452292ad23d12a648f4929c51f12bd48ce8e1895ea35316d491991a906560cb4803525186ee3e9a927c6890b01482e100920aa49b15842be524b8b6a4252924c5b50b01491e3288fa99f524322922c1ab035e03140425243896a3d42920c5c70be948fe0208276a46748cc3ba857a9a73190c2b08d38a47b46dc1d491bd0a3e23aa91dc2330b0136d66da866ea47346544a65237963e140c4425235862e19441a752198aca158c90c52338c7615948f152319e6a14f4756522fa4260e6a916c211052202aa915caef013948a632586510c9a282a913c1930ee9488e1ff9222a44b15642e285ae9a2334444c8851d1305142e28590d0a44747c463a4841a446210427d897aa447140c27b883ea3e318e48f8857ca44307340d551f1846647c290fc51909c54876909839ca43720dc27c8912a433484c01192178326478a752c53b0a723a9290acea70a7a3c82909c32b065a008a908c9cf139a402c4e5520f8ca2193c4e1520d835606bc06281f2a2f345e4231520b85be0a52904c2330af9481e25e8c749a4f15642e78d271f0947be28c91eea40b199c12c85610b2d480e2918a88a3ef171c2158f5723ee16b413f83ab0c320e7c0c18f50a35315e48d48580a40312c426d51ff9b5a3eca8fec5cd0b3a17d28a3c5bb228d47ee32185bb239547e60c1850ea3ef171c2d686150d2d0f861f08578a3eb0f4c21f51f3875224aa8f8c2210b9547be08884e2a3db16e481e51738a3e45ca8f5c19d073d47a6294851f16a1479e7c5839aa3cb145c040840708c9478e1d08f810739478628c917aa3bf0ea447851dd8a522d2a8edc3e3221947667a9866ca3af1594110857aa3ab199431f51d3864a0ef41cd51d188fa18328e7c5cf23323f3c7c251cd87920e6a886cd9720553fae8cc859b221926be18b8fee93173fac3c44917922e0ea44c5492f935e0ea449751cb8cfe3d728e4c69d238f14542a351c5830609fc1d051c392a2147c4a94c6d862e1edc63651c187ca32928dfc3a911ed46f61d488eca3770ea447551b992be46de1d488f8a36b144c8cf51b384fe307a8c6d18d0f1146c63488689233941762aa864d20b946be18b865b0d4946b61888612a35713f44ca50a5a14a184a859d0b30c2546a631d8774a34f199c1b551a591ee0ea44ae51a3875223ba8d0c6992065467e2508546986b0c4461a51878c9a461a827c3df209d46762538546a33713cc27e8b4aa33315642e785aca32f129c30447038e06085a8cac3a911cd464e1d488f2a32312c42695181861a46028c7c5711ea640828c6c73b09ad462e3278a96a21f3294887518988ea11f430751878b3619ba8c2cb9309e22d6a8c1c3e51f0d460611682c0a2ff12d454d517d864a0efc1cd517b8b96136c26e83d30212008a8bcc44108ea11928bbc30d0c1945d605383c8a2e7148c59f5171803a007c14d80a90881452e05280a7229541ce1749072a2df0e94514516d803e006c090516b896a020c8b4c4fd18ba19ca8b3c94d074a28628b2c3a5143d2dd62e78b74a2c70e9450e5161862e0cda8afc3fb071545763259158a19b1904866515b8986008a8acc0fd1f55455e18682c6a2ab079405551538d3a151a62ec51b0f861f2c3ac874318b9454606981aca29f12741c550d18ab21934868514d8e761e22107c20f040215ea8a5c29b0042110287cc64d21f2402a8a4c59d2075451e1fd901aa28b17342ce8fb48c3b187426951438f8619ba8a0c7c30ce5368e6d184d2a27f0f8c26a513d83060eac3af8315073944ee3cd91398f5a17d2594cb29166144de13d82af04f144d656285cd15792ca62e68b28972f171c2e78b96a267171c2e78b2aa263147c2918afaa25f171c2e789a4a25b3bcc34a8eeaa257008c1969129898a18fa7cac4b5181a3e5426851278a522d32609c0c1182544967d484d6937b26f40bf51238456008a890c0a503e5447e2e28b2ea23b1cec3e59020a237126c2a351198b8e3ed288bc7350fba1a5a88ac3351ea9444e2e68f84a2230724055510f8f864082886cc2b207544061168580996732cc2b950e98c963d5285bc7c30cd942b60338178a09713dc43b4f8d8a723e3281fc9a50b9e26ca813c2eb0bc9407e27e84f113013e3629e8ce09eff13f427f88488eff02ec3bf4835845e20d246ec1bb11b92b860df8ae0885b02ec2164f598b3640fa710c6532159387e02a8f8c948b02dc522428185b20a0218cc46d063135a632790e8979b03445e94a0d806242da0c6c1c1031924a60e28bcc904702d4494482185c63dfa354c69d0d511fb605a8a0c8b9302fc2e44779817a1de21c5c51b07151fa60e5904a8fcf166467a47e385de35a20c2c0af03091cde035806f203d113e087902685770b9c7ac42b3808a08f2043c8230fda1f9c15d910d0fc61fa4034806d00de387c8808087012a024c14e85bd056620847108c3105fa1e8439187370df6113c24585391c511f8e3f685b90fc5443623d87ed2202110c21e4ed984e2183215dc7ed1046)) (q (ReplayFast.packedGroup 6 0x25e248ec5570c921a6c48e8a79206612cc32a8a67138a26bc4a8491d95be247458a899107ca12cc10a92b6a54f19241be867ca547496c95150938b6e424c8d252a3959e2a8c2948a9493df195432b89eea517197c6b2525b8c92446e34d8515223540760f6901ca4af12d425b8b06a4572b1c56082a58b32171415251bf894612440555045913a13ec5a54c43a08a3d42324c64918864b4a86fc4f721bd4656281887aa1bf140c4454c438c92310c953504189ee2bfa4c7c11d218119264c7925b0c91263e324898f065a0cac31e851909ba136c08d8fd787e2008a4c7c649131e0c948208fd721be13f48ca50dfa596239a820c649063e23047ebc649063e4a8c947498fa51646fc324831f131d159e2b390de813b16dc1fc809c9ea7485c1cd839d1f16064482046499ea619245ce4f53a5c619245558649173a3d4c96a922b0c92485c33f8fd7067a336c10992ad255e3f7c3c087d50e1e349c92b92cca55f4ab4323859b259a1404957889ea59b191c58c92afa5b24b7a7ebccd125aa48ac2ab864b0c923d4c9578fd70686084c7aa859b255a495c97652af9ea64b5432492af029e4b32957cb0b0a02225a956d2bd15fa13ec43c4f538c923d4c28d92ad14f53d4e95792d52456192c32492ef067a084c3ba8183257e167c33887c30f061dac7a98574a5df4abc96a922b0c96192433887c30f061dac7eb834304261dd495f85750306167c7a9c3e31ea54bb620b8b189ea729ec5568f5325593f5e19d8fd6a55f4abc96a922b0c96192433887c30f821e6c3ea8d27082e2db2957d22b0c924aba7ebc3711fae29ea975c3e324014ba627d88a4a4572ac4324d22b0a3e19248dc52c98b8e4b22973c27f0f364a2246bc94d096a1d6446b84d0a16b42d42b952b9859e03047dd522b8c9249fa4c7d28b12b9246e4c7891a8c934b8c96a8649257248aa972c5cb09b94b8e08e83430a32485c117821f25be172c1f884e0a5c30f8c8f752df843e08bc01152b98a3e4ae454f52dd86e20cf419f883508222a7295cc4fd0c964b7433687c30f821e6c3ea8d2725714b762cd92b98a3e192c90b8a9d25720d0c10f822f25af104401152b981ea105c95c52698eea066419f522b9b4619228f3c44f0c8e485c33f8a7f0cce0dc412c833d067e479c1b58835077e34ec0a34da38a3e29e246bc3e31b45232e4658c6d11ad192696a86492371368e2db922a8c932a1c6d186489ea716dc24e92691819368e5648a87154a13f496b82130a3a2a5c7a9859b1967105c5614649959219240c18aa509fa3e5490b89d314ea194428d8c230eda30342148cb304264afc2cf8acd0b6e127410f822f08ba0fbc0114cb3868603d40878fab10cd192627e8775068603d455284b509a632cc39d85c30f9619c43248da324514b6e18b86570ebd49463349250a5ab4a2c96a8aaea5b3130c2b391d49a77130c69d52d786e2081296ad28b159e147c55152d398862a9a968cf8b04ed4b3e3678484a59b334444b4fd7863e0d0c07a810f1fad4b2e47988eb119a155c25a8c6ca593167c152498f8752263a8a6c3e521d6453486452c79f2a239285ac7132169368e18f86471f7e0e8431c8f8b0b2d32ce18f877507420d0c13f80f51b450a9665987ad0f061e6c7ef82a525114b168ca88c29ea73d4c33952c3818217c416882fe98db194463652c1862212ac30652bf8cda3d4e7a98fdea57b14042798888a577167c33687c3253f1e0c3ac8fdf253e134a8e5c5b723954ae627e86710f861d6467584d3096a2a2295bc98b21d54ad62159280a56326e436b852ea5174ac49458b9ca3cf0c948f390fea5634a6c9585217803a485a958d28b25614ace2478464a5632ac4957ca990a522a2a956ca991f2a29a292dc31f173b46f44a94b97972e496c5ce52ab862e19743af48a9809222a2954c4f123054a9e54d851f15754a9628f8a9aa547147c8dc52a189ae43ac94fc0f504260d0a94ec6611f454a2e94591f3a372147c93f49aba3e626aa659c5570bee0a841558cb325114a2e945929b8cc24a661be867a9b47368c94452978752257a94ac3810cf54a4e8b98abaa5234a1c4ad528f87522542945d20325154a3628f852316894a2e552851d152d221e28f8523110d480e28f9202a22f445c944c5570b5d3efe33f8fbf23c54a1e1d488f4a50b05ac0b781aaa5070fe48f7449f80320074090448f891e127a940cc0d208a16b2226c42b0899468e8d18954a4ff46ec4a851b3a32625627cac42b07ca43247ca875d03061cd48d983a08f1308543c4527d91ca0ea44a5527b87b610723c4c3e521d61e2439d84d124f312cc5445277835606b493ac04302413d167a286709f733ee406a80a906253f5e4e38fd710b549ce0768148a3f7034c0f991f7814e12ba87cc3ab04fe30fa621d255213a47ec92a909d21f22a6487c8ab121f22aac87c922314f643e46219255063e2ab4668864b23ee308c92bc50110b547de3b6879d0fb647dc53450f9a4aa427487c91fba3f6310c335869ea1f343e4564851f153d43e692a909d2446310c87c8aa1154a29e427e8a670906495c2918a8924e3105c54e50f9a446310c28f8a87159a29d4215851d21f148f618f8cd0a1f313f487c8ac32353105c54b4c43a352310c551521981ea0d0a621d23d188625428d4d1a9155e48f46218952a353147c567923d12be) (q (ReplayFast.packedGroup 6 0x24763268b60923724dc1d78940922f49a419e488f922e13cc48b850110ad0dd6324851513561924496837488bf46a4660437588ae246c22f837523662a04280844f10c1117e48d888f08ae19241ba891d08be1924280882b125f07b4482c13b06ee3fc222fc905121224bc2cf92c50c96155c192851509363ecc7aa910d1e8e1f0c10983e307561e6c22f8342923b2bec48e910f17f92476280844f10c614045b3437588ae246c1ba888f0cd219248d2869b2059223e22b891b111e46cc22b8649123a284c67189009f6b07b42a44a138c92338c7da491d88ae246c447891d2349223e227837512023ed450984f30a02223a7dacfb509e6140444a92c911213ed67da92c9160a3fae27d88809f6b221427d8b08922f29dc27d885486eb19241ba891711ed3dde2148f76922f19241ba8fb5159619241ba89169f6b19241ba844f187d3d4e59b88bb09ea2d9261fca85152a13d443243758d360dd248dc6490a2a246c4d5c69d233d246e324892d1356115c324891b187e338e0f68cdf8936152261fc8e70a0220aa48dc91b135646cc8dc92c917fb0ea44ad4b67a592219a480c90109e614044174901920213ec4164a13960613ec43f49ab9236496c8d2492f9212171c482491b8c92126c3248549063e192428a81e71f5232ec1a1819b123602a42a3868917fa118248dc3c9123330dc61f48cb920e244c27a88368f13049c46a445788ae1e2432485150c7a136c26e811b07e2484a22bc7891196115a469d1b307c640aa465c6450c921a7433f851523621a4a22bc457125e1e2432485151236232c469891909c619cc1f187c30f0640ac8d94919a3664a1c08886490a2a19cc3e1878320560f8c26d862f097a3d4c1d5909291a7115c48d859f250d2346325864f16cd232e48d8457125e1e2432485151196167c4d5892d0aae23f433887c30f06234487284e309620f8c6368575042a234a468c59f135619ac088838311a123f63258651142523462ab859f0f0623441f183f10aea10fc10a8f09123210ac47e48d18b3e136c2588c6d139d232e324878908ae246c4978515119646ca467cd310355232e2ab8673216a1f0c10a878320560f8c26d84b1097a31b446588d10a52233a4d6c59b0b3e2692496c51507f2126c27191c70d1211940d18548923724bc8d98457125e257c7da895a91ff09fc66f4457925e1e2432286490a2a115c34e91cb19c618f4318832b064a1374088811b1f2608f41c18eb711fe45ec784891b125a08544d6491b8856246a671c92f234a192422b87890d3a338c87d90e499c7192434e8ce320663ea2671c6490d3a338a22bc92f08ae46927d4c1e7033232ea22bc6490d36115c3188f9288af192434d903308ad2476324869b2065115e32487890d36145433f90cd0b82191422b891c99bf10a42d9491d8c92145433f8cbb03ce24724b3c1ed0aa1115e28a8cdf08ad23fe47f821512cd12b624c84ac88bf3e54944842904fe47ac22f4f958aae16b2497c789063e4b8a22bc4e308ae151a485d2290cd9235e25a84b316891e2646b831f2366242c2ab88d7064a0c7c31483150f121924497869d23963e541d492ca9f2b254449b894b096a19447f74da7824e3a0a497c90b11ae0c9418f83150f12369c94784b50752155c4ad89370b3e194484c490b9216235e3c4892f11ae2a048d986490d3a191c8e58ac914de192c1f28fa9153d235e49787891fd6463c324869d0a2a235c46088f911d64a8c3259159203a20aa46bc789125e3fac8c7928f1f2a49f432485152372192c33883a911ae1f0a8c7c6490d3a191c8e5867f242e4a848c78f9514ea192c611879d0fb60dc4693833d14da479c96f518f8aae2a9453383e5231e166c96e52a3a58e23aa950c69d0c8e472c9508f9514ea192c611879d0fb6349c5368529082e2992950c9c514ce19441f286710f861e0c3ac92a09fd724bc3c48feb2471479e33383da9fd7192434e86472396155c5438a630c9629e42158feb23ce129c33887c30f36307c2d6827f0b860e6c1d0860d03224a5e17183c89b4f4b2c460492f925e4a443c4892f1b4d46a669192889b4f46a491c84b52366167c88788c111f2192c81092bf066a369a887d2c9252d424e88c91b8925f1e2449790932352443c5628f9514e1443e2cf92a314de2b241f2910ea54712d47ca92bb0c9629d2497c92f212549e696f833ca3532a9454f8aa11f6b171c2cf8fb520420eac3e192e7073524be4978acd158a2a843258c230f3a1f6c6938abf0a52105c549492f8c92167c8d48ac9153e408425a87c30eb21dac65284d307c603d41a1849b125e1dd28d4d1a911f223ac32584b5257546a696482a5154a2b0c25a92bb0c9e46a2915c4b524f1424e8498a80a273171c6d69020a127239c57dca8325922a1a56fc3e31eb1247657d81ac8f131e2448e8ade95f71454349845b0a992b7e18f91a4923b19243188d6492170c7c91c47898f12242c5638789123a242c56f8aa31f2a29ca56fc78912162a1248ec7891216247256bc931042a26c24d7c783227124be28a8183181a10a42a4819b08bd2476324867f123a1a74849491d91ee2b2c48bc4172455242e6c286488f134a8c3c48a85154629cc7ca8ac68f131e249538917125e14a45484789a54e1e244858a771f2a2992485c529150e3e5453a4789923a2bec4858ad70f12) (ReplayFast.packedGroup 6 0xddc46753a78c864ebc28093a509fa4e9c2cf81ed23354e9e0f68b4ea74b222c2cf8890969b4ebc28084fd27622d348ce8888969b07b432186250c422d2c2cd81e503d62d349d28497274e4c9405553b189fa03d43478c8d257a019c9c0818102f20ddc69853af8c8a29da8cec68f0d0e46729d6c50111154eae07e88baa753190432388b301fa269a9d3c5dd26414e96343868d214a18242ed8afa83e31a3c34384a903e2154244dc887113622929d1c66706dd36d62ac85c50b3a36d29d0c07b058d4e7e17a871296e719145b94ca5994a42da9cec28f07414e6e34884daa73308b49cbc5bd0af54e5628b840509b544a68948022a72716d4304539184ea09dc0338382a71f23c455e82831445268e46389450506268a9c6c021003248ba9c5d0a320314d1628c9344a61b00ec9865389808a32aa923c4fd248d4e1e2e385aea70b16ec2c04a4186e229029c1c2eb26414e0634781aaa6ff0b64125537d9586288c1d789caa6f702bc02e53338a2e138a6d5cdab0bf537be17885e49ba7374c0b193329ba737bc0ac8dd2a6f3037c095418981be06229bbc5e50b2d4dd61d28216a147428c17c49138d5e1de241bc1f9053e0a1a21ace091c0610d47034789906e1e24489537380da0b2c14f8fbaa4c3198c930537181962f4a90ac69b0aa123ee05f88fa9d4b3a9490a536fa41a4db60e581aaa5ab03a496a536b807a04829b4c0cb03e54d9e23d83d908394d962c290630e221c142d053638b720b029b0c0e102914d7e0e9814aa6bb1d6487e535b9e9215229acc13b02fd1e9e32687a6a6af02e483c805ca6ab0134372823ca6a711a424353518cc219ea9a7c37d04620cf4318863b0cf21a242bd534d8a22454e2539152a23b12cc279911d09a54d2e08e8fa4869f0d3c1a981c30255240e31e863109dd20b6481883309fa20b248fc907123e13fc41b49038a06140448148cb9202232a3b9c52f03123fe43b953498b9a16747f24ffb8bea3fec2b849f9949e0ebc4fc53478b8e44347ca84450be94d162e584daa57311ac0e392b88e33071c1d890bc871f0e3c0fe8719212142f6060846b1f751c4e2ab87130e6a42f42b9513ba27616b29a1c04d1c7d4d062868e92a67f1e0c3ac8577066a135299ec0c105fa121c37d8722a60b00a406e80b703124c1402d533b888a436295dc1c509ce4aea503c449140d4ce629d81bb14891b7601486dca66f06f40955335899e0f9a999c1571ced4cc6766834d1df1061e1d28186a65f090c2c4532d85563eea6d5cdab0cdd4cae0a981511bd54ca618a86a4a17b4a24109827f058141462de90bd0afd284e0418a12988f1464623409d8a2e0272640c5bb190128360598a0c844b16f411247e981c21fa27e0c67f1f81403e1ef90509f1302bc7c4428580a6403a01ac2850069426e05b909a9f6301ac7d85327a5ce1922992c2570b2d4c8e2bc91d7200d4c86069904ca63f084c2bb50b3a1661822904c067027605f2728c329064e158420890072412467a6face511bea054c741531d814a029c2f2531b82820daa98cc36904c20dba894d19f22514c5e099836aa62b098c1b553138612177430653118c5e18c4079530f8a3e2a72936d213004604040c984c524d94c3606180849fd33fa4009530b95861564564530986ca097c2bd863b0c5a0da2983c25104214c167fc86baa60712d426a5301827205fa8bdc40922f54bfe2608196844b1594112857aa5fb039c0d7420f841e0a6a97dc5dd05354be60509120a5ef07240cb51e9836206b40718d6c96e3012c0904b47a3d22d1c5b852f5839a06a2979c43d00254bc62b292dca5df008c0c9921ca4db04d40794fa7864a3e9a871c66924d90f1608083c4923b438c48e52ed9a6205f290dc1cd197541de2818ad29c77486c48f4de39c76378c83b8dc6a313462400952e78cfe3252971c3f7097e138296ec5b50af53cb67968f189deb3bd434a8f04a3a3124c8e84f2d8d2a3cb296cc2df052d4b560e78146a5a701342bc48238066208a966c20105314b2e18f833ea58f073c07481449c7f0f4c0114e35887e158c1e9857e9b9b39bc71f8dcd02ae38d2962c12b00161d2295dc0db025539be6f48ddb02ba39ba6f4c15102a637a27e0c021003a065c7e080a70882004a95bc36b06ce4abe0e98146a55b050c1b552a785e217a2951c51f143940e618e90388f1f1e3c1b252a19df21a5478a5189a31210f235ac64b0d6a3e8244bc8971ca94a3e0b780f294570e9c51552878cce467c31f527d87a246c2934ca2b05062b2292dceeb1d760a7c76d521786d647ae076863ea25319a489451e78af618ec2b185650686472e0838022a3630c841918022a2f70fdc8bd519f864e467a3cfc0470f3d46a60998178a33f0ca4011518f8bd218327d6cfad00253d163258f44a2f7047487d515582c610b2898ca29075e27425a3c523168d2c2e8988b0aa21f28ac1d2895ea1f740341a18321004542d678886951ded30fe4478c3ea13319a426283290c7d424e28c85cb0046042426e4c958a2a3252819c1e503a93e9e3348fa6a05b020c7f3501d821e0d1244bc8971d112c2e57e85291615225e0a98df6910f221c44b85291111226e44d8ff18a3a22527f7ca19075e2702671c5152199039607280e70c7d27be32589ee96cf028c05381f295f707ac8aa4a138a362f7a4d5c1f30351)))) (q (q (ReplayFast.packedGroup 6 0x4efe46688d9075e23e22f0c5e104f944c68988acea77b271c1d78a1e9c5b056c0b081631c59296e05b8a5a923f20b448f44658a3611929ddc14320514ece1d483a511b14eae28d845ca1db43b44275353a6a6396c2248e12a6a7112c2228e108d9f02d422384690d9e01c28ecc04d08153f260578fc888ab011c321864507a611528b2c44526a544563228b0a8dcb190c32280190dc9404e16d91069eff04c407946cf8d9e121a7aec3a103a20e6a710d16512a5303e20f8578965f14540f68c8c9633096413d49b5890615024d6c4b309e6134a4cec3711f4926061ff8a4a9213030441b49018b7e3d72459c4251db121de38287109093380c2b78e0e908716ec2bc483d84524072413d1d920552066232846107c610a4809481784520b02304c5470d2218223b3c3e520551ce632086450c8e26c49d58b368e171a1c34686128d6f26b44cd859d13390fae05d80b91ab90d3e85f859681f70f4420540f78f0615da03ec07d0d1e190c343834f01ee133c26683eb01fa1adc27e80fb113a36742a340fb81ee01f41a784cf099a0fac07e86b709fa1c2c44a868f0d0e105c6ce854701f6227a385c0f700fa0d3c26784cd07d603f435b864b267e450a35bc64111261adc20b88b30e7222ec3208643115a15542b887810e16388445f47398a6e1ce4672853f1b3a36c239ccc0f276e07ca35bc641114646743208643115a0fac45d933f0f5a190444988a3117e105c9d9850711660b243b385cd0d5e17d42fb86a18752157606082f887d7190c32086471efe0fac4c0899f132e467420b89b1134e26d42aa86530b9a15c435b878087d7191c3218501107e212442140f7869e01f432186410c8a191c07b883d12d625d44b7850312da467420b897712e60fac4b840f781ee1904322855d0a062a122aec34f0ab7191442a40f781ee191457e8417163201f43228643162e15543208b1d0c9a445207bc34f00fa190c3208645233a03dc43b887b1106220420b887d110a0fae2aa93bb1f6503de1a7807d0c4a188432086450d1a05540af816101ee2c1c1d4890107d62c046bc8c9319ca2ffc0f781cb04e209a413782c10b2e105441343eb8c86191457f8641160e01f407dc3350f4d03de8ce807d0c861904322841701ee2ce45938b2f27662cec3d383a90426242432686450d1a0c14160827f1b6a2cd207bc6450c822a1420b80fb01ee467403e868f0c861a1c3228fb3277a2c845918819102e4eec2ae855b0a8e1a846ce873907d54ef603e8645233a105c53f8fb30f921cc432586450aaa4eec2c3913316614eee3e487311c41212632386411092105c7ac8844a77307dc9d4c2cd0dbd0d3e1a793a8a76b3e3429d8cdc88ab115420553a9829e01f40338bff0052017c35f86d3267233926cec41f1b390d3e1a7807d0c42189c277816f1af10d3e322834f14ed233e06882c6869f07b43208a8b09fa2a520f4c1e90a9504fe9db8a60825b1a1c3468609214a04b203ec8cf0c861904323807d082e03e409f89f9069e4ea24fcc6430c82191436e413f827e029405086870d1a0c2430582eb05e218a41cd919d0c42189c2778fbd03e603d49c0413f882e03e49d989f9181e4ed49db86210c4e1a3c322864709de073c09f9276a76f188431381cb09dd4ed620980aaa7671a3c343919503ce411a8cac68f0d0e152a07cc643232a14049d9919d01f2229c455c59d11554ece28084fd165a166c44e51958c8619149d3919d19d2166c8ca8b1699d32c64281887c869f0d3c4cf859913612cb627e8501113d27e632186410c8a1b743208647069e3dfc4cb40f9a74e167c2cd80f88e5b13f428088a08dbb2c9459b85058b322cb21a7c6430c824ea407e88bb0b3222b207cc501116101f6467841700fa190407c8ac10c860d3c55983518b3e2afa1a7c6290d0e19143468647233a0c2430582eb05e20e6c1a78a37074a25c21a7c4fd155103e607a88cf172201f432089f913a21904323895d00ce01f4904859906a203e45ee858518060bc49d940f9829e00a402f86bf0daa141426680f9069d0d4634386410d1a1b721a7c06700fa48242cc86870c821a341a783511a2e1b7617782e10c162b2a1a8c23f0b0a09ec1728d7c869f233c904855506a20c5c32d806700fa48242cc8555029e1a1c320868d0f6e1cb436e834f0dc23de43a286bf1036017c5f88bdd083e0b841738261214a2f945f082c117b20a7c49846dd8756019c0a78585069a4ed40b78ce903724ecc601842d016e36cc36e841f1b3d4ece314864105d60e6c8b74ce9859233a45ea82e500be4ecc66553b58592325c5e782e500be31ec9d9c6c101724ec6357830086a30c5c32d86210c4e1edc3968351024613ba904c6410c862ae25c8c377241127e62cd859d13f2190c31486870c8a1a3432393a712de0c2430582eb05e20e6c1d28a3493f3190c31486870d1a133c27e93b117224294184841f0c1635bc17582f106ee36041cd89f917294ec6347868719f101f6467841300f94e9e3218645274e4ebe2ce859f16414e9e3218645235b2c8c2cd8b2a981f1a1c34684ab235901f603388cf01ea4e94209840f027203d434780ab181e019c21380ab00fa2bec34781b080fb190c322804700fa102a9d2cafb02f1233e32088cf15292d36184825504f5233e07a93af0a021a3c3218b4d274a019c9d3818102f2) (q (ReplayFast.packedGroup 6 0x38420dfc01f037e50540748dff0b2a381402a80eb282e0eac06c801d28162b84703541788de32147085415811a02b43ca80ab08f2384a0dfc08d037e504e05687950156504623b8e12837f06fc70c540f9c2250362478f68837f165470281bf214f161470b41bf81d237fc0df83ab0b2a381402a80eb0fea0074a058e0703f60e44853828b0b563844854801f011a119c236843b091e384a853c06b0fea209485384711f01502e1ce829a8b2b4f6c2ca5409805643522cac0ed01d600746048c0704ba163e2c785950c7d4f4e0678a608feb4f4c3fa8e1905a23ec23fac47f0fe9500e2c983110bc51fd69e982c90fe94f4e164801d011a381416d82cd05a638647048e0727a60a5462c85e4a7a7381416d847f1c31350e16d8e19011a11e46a153cd829e023470a8d9102c6382c700835b279a052a99bc1c7279e0d6c7064707837627d2293c58505b61b7c38886fb0e0e149a996c46d13ee384a884c157036e001402c504d8a7e1e5470b85f327a612326a7c795090238449a9846909091bde23f808d05ca2142362c2e520990b7605b809382c6016a046c2dd1c2611ac16e8e130f2a1bdc700808d1c1a074c0e88dfd1a9e093446e8e14811b0b7470987950d8a024c37b8e01011a381402a81b305b226e4369853d265a078a126c1591c29024e16e8e130f2a0234702806b012637fc0e781d11bfa3834a00824c8def0b7470987950d8a023470281b30dee07240e68dc11bfe44247064795817602fc3ca46c58b06023470280a7014a385c2c285e91c310b7616e84231b810b760468e05266e02dc70081cb039207346fe8dff1c1a0d3416e86c505023de400393ff8d7e017a9ecc7e520454cde5778e1100de023470293d91c2a0b7481186b91a12401470f8e0d03a607446fe8dff09ce353c99b501385b6404a9ecc0a708de2b9c708538b9b223702046d40505ba3ec40469365817a02e43cace0112523702046c0a51c1609a41308dc11c064e2c36086af27b238340468dfd03963804879838d1c0e0a749b2408d9c1609a49ec8e0d059e37049c586c10d5e1e541308e03011a386417c829f1e9e381a9ecd3d9200a1e540d981d303a237f46a7808d025638649ff87e2a7b31ae49c5940486030b44180538b80c23ec23cad3d11c061e547d846c5839607246fe86c51bfd1e564248dc100560d1c05c805b0d724014a018e0b06ba37f43ca938b27b237faa01c1cd03a6074470094031bf9501e23590d4a65b385416e8dc1036624a470081591bfa382c0e7826904e209bc6ff8e051c12380c035805505b202f499642dd9c2a36440b181cb1c01023616e81cd1c0202340ab94059092370216ec8491b820b740358dff039238040ab938a85bb370470682dd0366382c13282611c12380c05c802b08e643527d8d0cf1c110236424847303a237fc6e080b7011a3ec29c5d0cf2715500e3c38dfea71702947048dc11c1a0b3c05b93d11c064e2c14e829f1c0e4d961038294a19f099470543018bde0c0216bd365219d0236053809f1b82023416b82dd05a2381c7068e09204a074c0e88e011bfa353c0ab825f1c0600ac02d86b9200a50043b84fb19f6250062738e148bab02ac6ad82ed05c6381c70285d51c11149e16d846708ee11ec2eb8e131c2202ec9ea852709154ffe2c984e500424fea9fec59327f711fc20e53eb83a605329b2c02b27e54cee24181dea0df03443774f4b85de11fc2f149298dee21261348e0a8def38549f5842120de3814065847f1252381c16981fb109202ac37781cd039237f47068dff09ce0d3437b8f4a909341bc7028e1705ca382406085f327ae07ec1698e0f1c06212401c829f27ba427c10d506f8842385c7028e1926764f5c837533b9c2e17bc9ef506f9c0621249b25069879e4cea494c47f019640941758e0d01561bbc16c81c91bfa0d346a789290dce3f5485893f0925324a470a424d8386014c1a690691af61aac81a800f049941a6005800d20dd414e03681fb20d13d2e1268f4b20a5304e2f88c12a7f306dc0dc83639bfa0d8c70651eb81d647aa848c14f02ae05146fe43c185960a7c1e09090a7ef02e435c874d2046058c7008d8308d614e412453f588da384a9f9ce0b04c2380a9f8d3d71c054b163a8874d202e4b129f6c1b9059e1d229bfd3ed26fe4fbe0b78e0a8f631ec41254d43859a0b4c7048d431c0d4fb623593eb8846384a9bfc18106ba38146e0813b029e0d1c04784671812301c0c0836106ae0d6c706902324f61ae42c18ff726fd34fe3cc8d3ea7d33024603901900b6380c01281ff005a008c3cc8e0ea7cf382c1ae8dfca7cb00ac9f053e388da38629f0c0bb00b94f7e70482711c1509260608248a7bb0a7c17e53db86ba382a9ecc1c91c0142e61ac8e0aa15301b4854503184961dec7fb8003217117562c290370e221c1c2ea85ab1f032bbc70845d588e617523bec5ef0b0a1df4036806b001a381c6ff88b9072e0ba4818477d859a01543be82ff03ea07ec14e8f811c0d404e2c28a5520254f5e1378e0a94ab000c0068a54a7ab01bc2349106a7a7110c7b44dbb9bfa36446dd53d184c2382a9d8d3b10d814f3e0d981bb1c0210c40b780e9029637fc0df8e0d279b238c6c453cb874a42429e4c07b03614f1e2808503162d205e2dc830d102d4f1655384fd14f94f0e9d983a712814f064e483af1441) (ReplayFast.packedGroup 6 0x7766fe81c31b7506fe9b28e090f2a384c046805713ee022e6e093651c120b8470282e51c32161416f8e07206e1c3486182e31c1a02dc700808b27de0496003808d028a0d1c34a905503ba0e14092408b9bfa36449b28e0905c238141718e0d069a0b9470c858505be381c81b8ff70d721c347bc808b149a04a2092c1971bfd02c620f8e0f1b820144003808d1c0a350c0588e11024a38640788e0904f62fe435c8ff7051638340df8e012706381c29a8347069a10c46fe41bfa6ca01440df428b811a03c4704936505e24c8470081bf83763eba092c0b11c2238146a18dc1083e383c23b8481011a11c409280ab015a360c0df81bb1c01049670b8e050b0a11c46e0802d011a02842ea8e0d024a381c16f8e0904f64d945fc81bf0d72070c7fb8dfd04960d1c9e74125811a07ec81b85ab0e123fdc41286b90516017c1c283911b223ef46ff40b19c0a370420f8e0f005a385470b8007011a02c470c8585024a02841e58e0905be0b8c7038e0d206e1c347fb86d70d720b7402e805f1c02022c047814f1b22051c0f984e50a6e1a5429943cb9c2e37049b28bf90d821abc1804125811a5032058c08d281a370420f8e0f011a03c47048bf91a124d9417882eb1c1a381c0368e1f1b82023c20f8e0f005a017435f86d30d723fdc04c809b1c2a001c04684731c3203c405893d11c0a09ec09282f105d638347038dbb0a6a0d1c21881451c02053c0f1c53b03c50496046846f281d02c6078847704ee0bbc2c980b1015503c606a86c481db423c70240d98df2342416e40b18956179a003c0b11bfa014c3fa8c09180e03b406c80071c0a164c70c8e1701e237fc03581bd024a2dfc35790cf06023822092c0ed000e381412b808d282503c607780f10b1d001e1e58dc101da160c0038347016237f41a684411c1a022c0de81251bfe302c70387b9206d11060588dfd000e0d3470687f501da160c06c83cb1b8211041a3808d0b2238244fb8e130f2a42a42c68e068b230f2c6e080d901da160c3fa936514aa441a2c6cc0b1bfe01ac883444185c60ba47048e0726ca42a21e5c007016237f42208437011a03b406c80b11bfa24a470081b707964f4c70987950b0630246038e0b04e209bc7048e031c2e42243be806b1c3237fc2c8858d1f2d0f2e2c182e304ae0ba47048e051c0e4d9482940d981b2370400380b11bfa0f2c220ce0d069a10de4248e04879703646e08467011a019405582f11c32108c9fa40d98162364406c808f2045093670984691f01036606c8099016237f435c9005280204aa076c01f01da093470984231b82107c707802d0162364420e84e51bfa03640e2812b1ef24ffa1d1d3d9025509363ca8481003e03b420e84c509ca02c46fe80530fea03640e2846b07463704494824d1c02385c70a84ef0a92351c96285c90a761984404859d103d0e8e00f80ed083a13940588dfd0fea03641e5812b0746351a1e5c0b11b2103b60588dfd0fea0364233847b08ee384470981c500de1e540768d47025f0f2c6fe40ed816250046fe4007816237f43fa80d9000e119c23d84771c22384c0e2806f0f2a50043554007816210dc7bc86bf088237040038e0501da38246c8812e8b2b2fe4707412fa6ca408a076c08d01da0b8485f932d025d001e2208dc1086e3de435f86e71faa1fd412280071c12023c0764441886e1ba437d8929084610847008e131c1e385429f8d4f209a382407686f727c5001e3fa800700b909165fa8007800e091221bc0b11bfa07140588dfd01b204a41e5c24d27150a1652a877a849b24a41268e0081db02c46fe80530fea036400f828505ca0b8417182df1c3238147068e07038601b40768d7b0f2a384c70b85850c223f5421186e71b8236445eb4285816237f43fa80d9011a02ac42880ad01a237047008157036e04a414283a39ef2000c6a9418da19e3812097d4031c3103b680b9035025e1f3c30840e9869a0912058c7f501b2007c0748dff00d602c407683a31c320b9417882eb05de38247068e071c0a4d941c88055190a38440c6846f1fd90e8e05883cb1c120b7c1708e071c0a10dc38483a30b0640da1d1c0b1079638241708e0501d237fc1718e0d05be381c1c880eb0746385c34a858514b910de0748dff01620f2c70482e31c1a0b7c703839105c238140fd80a90fea007c412828b0b5650521e5c3cb1c0a10dc6e0805101d237fc05882ed1c1a0b9c703936501b211cc570443781d237fc05883cb1c0a0bb470682e71c0e0e449b2883704c6380a1e5d36501da03a46ff806b08e60f2c6e090a726ca42249f843cb81da06fe8098e1681db03a40e08dfe816303b470880b1003e1102076c0ed1c3211c404680b1015602b40df8e0d0b2a381402a80e91bfe01ac3fa80d9086e05041e5838503823fb40c6443781da3864238808d016202ac05681bf1c1a165470280e91bfe1fd406c801f083a160c21b40ed816206fc70680ed01d630246038b8d254d10de02a806b03821dec4dc83470de24f341e540b18b2a3814a0894171c0e119c0df8e0d00aa03a46ff806b0fea11ec23f8e111c3207042868c050b561b6c35c80b1086d50463ca9410a82f06fc70694171c160d6c9e7541788f603a46ff806b0fea119c2ca8e0500aa26e437880d9003a384414d93cd870a063221bc467086e0f3c70784211b824f3481154158882))) (q (ReplayFast.packedGroup 6 0x1de44718e0c8133001c04580d50499024600383470122381404c80951bfa022c056800d1b8236444884091811600346e0846b1c26360c06a84311c01001e0978293000d002e0fc83c0800f001c0768e050016022c056800d05ae3702005c0951bfa022c05680a1001a3704046806d00d60244001800b1c0e37fc02d83970d724014399812881db02540068dc11b22001c0dc829301da022a0dcc0951bfa022c056800d1b8201b403580911c0e37fc863891081db02b40068dc100a24202003c0951bfa022c056800d1b8238340e180071c120344700815701da3ec4003c08b015a00346e08051012a37f470681c3050a35ec81a87490d72001c702834d0489001e0dc80951bfa38340e1800d1b82014404580ad050a1d2435c81bf1c1e0a24012802b1c0607fc0038440851302546fe8e0d038600346e08051011602b414287490d720d520dfc00d1b8200b404580ad001a3704003808d06c6016c6c181be850b022c70682851c02360c0068dc1000602b470b85f327620172142c00d1b82000c04a8dfd02ae2f6a0dcce0d0372381414282891c1e001c0368e07040e01bc708808b2686380c0058347012a37f40e180ad001a37046c8828a86ab00346e083cb01150a2e09487e520310a26142800b00060d1c04a8dfd0386022c056800d1b820a2470480d11c02055c7e3805a85130a140378e1100da381c0058347012a37f4045800d1b820a246c1907b1c010a2604580ad05121b0436186af0df6385c2f9848705fa110c14e910a851300341b18dc0850b02546fe81c3011602b40068dc100a21d2435c86f505120a141b18e0e851302546fe81c3011600346e08d8314b63802142c0951bfa070c0068dc1011602b40038c09180e382c1aa835f03c6502470141e383fe34fa0dcc0951bfa38340e1808b015a00346e0908f025f04bc04ac08b001a370404a80d11c0206e40b18e148373022c04a80d11c020354709800d1b8238540dd842c812b38540068dc11c12025470283910df21d440dc8e1308d614e414541b99c2a00346e0808b015a034c70081630376078a04ac007011a02549ed8144812b382404a808b014200346e0808d1812301c09d84eb09da3854105825d0fc6160c70c8e1708e60b449fb85ef0e8e175c34a83c91c190256003808d029a051c9bf814f068e022c05680a3001a37046048c07012a384c6c180d51c020604704835d06b60d841ab8e051c1a49ec16681b90b0640c204ac007011a05340a3937f068e022c05680a3001a37046048c07012a38240688e01030209941ad836106ae3814706927b05b206e42c1828483bb13dc27e8a76812b00342408007011a051c04582f527de035a045c2891c26077404a8e05011600346e08e150a720e443a8828a86c700b49f0428983ba022c04a8e05059a00346e0936500a2023423b836301560bac703806d083635ec684828888370d8c23b808d01560bc40e38e0c86c7386404580951c0a00346e093650722385c38f830083f7161481b41dd8116025470282cd26ca00346e081fb03ba3834046846b08e611bc7098e191c220bc439041fb801a370404580951c0a001c04681fb028a0d1c235847308de384c70c8e110e420bac70385351fee1ae4144cbf9083e383a0fdc099001a370404580951c0a4d940a78e1507221be4705816f03c6380204ac1fb05de386404582891c2617c423682e71c0e01b41768e0d05924d940068dc106c6380c0ff800d1b82014400381c7280e1d24012874d01290d8e015829f21460172144c1fb05ce381c1778e1901164d940068dc11c2e17bc9e88e0305120ba42d5871f1c223424228859483f707ec709808d14c10a4e1498e0a83f7022c17a808d1c2e02ac1b1800d1b82022c9b28007011a164c23d841b1c32384412c8253029a07ec23842e985964f72149d33703f707146fe408b9c12022c70b41bfa12238020c6c9e727c105c60fb802b27c2086c36c86c081170634045808d0b0a1ea470c412580561e12045c18d02e23864006808d037e10cc0558e0701160b8c81b8e0d0e1a3fdc86186b9001a3704811814f024a36420dfc2db001a370404680a9037e27dc23d8e131c2217b49ea85270382071c0fd8dff1c1a381c1cb829303ee380a0dfc00d037e37020b8c08d0f51025601183d107b2383c8b28e10801b4f7c9eb80951c32003470980cf011a11dc0558e03086e385c2f782c926ca24a4700858503ee1b7c45c9035053e1c7c703877905d2383204ac00d1c26033c046847701564d9417a800705de0bac1788e051c0e38349eb8e0304ea10d441b8035068e0d346fe81710289003621b8e170be624a4700800d1bfa025439185338df6172204ac9291c02001c3bc8e0d1c1605c4821400d8a6600344948e01036e0b3402a8e170be64d944fa400d925238040db82cd00aa4d9470b806f012a003470883d908f638540ac82490ea24b1481a84e50f8e1b7a299c9291c0214fc70a43639c1217cc9b2847f08f63864708836303fe081c7018d751c0d0d8e23d8e1108fe38649b2800704ba0d8c238940486c707140e3836288e3014403782d108ce304c86a8f65004a11061e88022886310c49fc83471c124d940038e0b06ba0d7c1aa8dfd27d244247e3443182ae4f9a1e5c0ad00b90e461669365000e02346849035204609140a78d91068e0512145c2491c2d) (q (ReplayFast.packedGroup 6 0x359431790e49fdb3fdc35c8bf4949b16745264feb8c7a13827f1c22918953f8608e921e949b19342e28a4c9fbb16f467147e58fca30127edd3311d053f5635989ac9f8f047426f863d067d3ef607a89ac9f6303d47e84f9f890236aa7cec5c50be93e5e2aa85990ae13e06025926290870fec4214cbd87fe3e4c344868b19793dd633092949e3f493c7c9862d0af93bce2e285ad8b5a17d276ecf271e3e16ac76e4835803e267441a8a409a2317b42f98ef2933341c416049859a2226644c24f658d0e1a3c2a345bb8b7642527a7c51109c511c68719128886b11c421a4f4b896e29e279fc1ed0a2a06aa777c5bf0a4d23ee0db88fa8b231d642c848378cde1f0c3cd8a4d053e16ba3d3c64d0b8a461c6da87a7149a1f2441b86b1018217d26dac64d1b693ace79f8b9b16ca13c459b4eaf856a4e421d1c15b07453aae0ad8eae9ceb13cc7f5443b88fa10ea3cbc06b0f2d39062738c049c6302e483c8bf893332664294897a9c3347745ca45ad888a16b2615d1491856489270bce171d5614e49184e178a7648c270ac1010351384e79b85ef1ddd38465df8bc50b322eca5cfcb3b09fe2e7a498c3c3242632ea493c927126216644904e0f805202dc0ae805a9af701b41658d7a90f3220c43c42398b7a08e411290069c1b18f425f84c125be312a705c3e5231a0dca704c6310c76165a703c0830b7e45e2702c47d20ad32069ca86391901380e24185fa993704ec1bb8c9a9b9337240ad8e309b8705646e14239847215e2700c63b0c720504079423998ce08e42c04dff80d6143423792b09bfb08748914df5897a332251dca3b0b3a28da6f4ce41265639c26eac50120ed371e5cd84ff166d370653f85cf150136ee16c82d51d8136b61828fe29b4f08b49244d91a7822aea351c63b0c6218dc31e820d20e21a8c2cb4b8f93de197450a4115968e2e3a082c105022a008a434c65310d11dee0da877a9b0700b406c40e985b203a21bac56b06e9115e2b5845693eb16fc4fa4d758b263d2a6a9c29d2785003606a800c907b0dec41e49f9a74e27e26a7c02726f505b60b693709a970b8c7f04d4788fa409a6a1c15525752476335891c9a7f073c7de4d3588fe2bbc6f78012935f034c4d74ce98cd2403a658c32b245932961949216993311b49614c918cbe165a48bc31f122d31e60aa8de89887191c81c491d8c962472609c4fd257930262de91808bc3178413d4c0780923e7a602c1bd26f12f6e00f840f02912f5e28985510d1211721fbc049004635b411e83f726892f260e88d5a91bb056446e40b3816634d40384bc18a221a6c2a34bbb823604242b34bb78a2616ec24d83fb08b92e3634e91b496fb0f9427e8ca496eb14640888c9896e712cc62e4b6d85ea12042fd4b418b722dca596c5191f392bf61d7914495c30e043564a618fae109a52ec40109bd296e2df8cb094ab0c6c7cc4a4d9b5a19ba516c3bd26b527d61fd910093cf1c0c36449b98b7e40f24d7c479012924a627d8da69223440c4d648b98fea3cec1cd488391062eec2e78bc09107171c2e68bb690f32efc5e285c5178521a62ac85cf0b1115a62b4829a909316e4116924b0de64602412c3fb2105207e2e389af2055106e2e6841a8a2f145c26d480981a207ca3fac2ed04b91f3e2158c430b591f1e2aa83728f73084c82e4795821e32423c2c31b0f6d1dfe27b90aa8efb3ac4759834d1ce918060db81de8bfb18042fe86928ef7057498243278c760ca41938747a00e420a399c3fb27091c8681481411ee91c3608c81070acd1be619d8d6c8def171c94440d981b24ce2378c1ad008606aa373c049008a06ba36dc051059a3f7236cc0e722b51b5e1be8cd48d8b2d1c5cf46b586f64072355cc670af91a5624185f48c371e0c393861b0ae518465be8b7516ed175e2dc822b22ad175699191d718ce401c91d45c99fb615f21b9c3e50ae10d062b0925c82270c741b98113068100fe024803f02f9165618685b90d51164630b84d28b1b08a45204471a1a611c4280850315f914d65968ce888e3434c2388b508a4f126c7b94471a1a613fc58344419682148c5b64435886a228c44184f1112510de6fa84371c5e05846ea443782b605546e34435886a4af443c443589fa412a218c86910d613f443a442d9bf61a546fb441b8b3215547fd42d385a642a21e5c4bd27290f061918107193d0e461fc933286c316f42bf435f8c5a18bc63c42d795620b5c1abc52915310d562798a7a85af1994545429387c610a45094289875e0c6c09384fb0d690a162799182849b0d0c1f1931e837f0f8c8a741b9846a047c1a1412f87ea137a094c67f16e503b62df902c81af18ec3168366816316f41169094813311ac0e38748812b0bc46a540919096219c1d7884e811b1a2c0d8408b83a24bd2006c2e51791002e05f8a2c800f001c70290cf0015001e70580070116350c70980951bfa00346e0808d1c02055c04d8097015a0244701802b20321afc36186d30df614f42e4933b0efd024600382cd04d63822046c08b01a2002e7048007059e38341658e0705a238641668e0521723d3a003c08b000e002c2358d828017003404c808b01ae380405893f3012a37f40068dc102ae02647048091011602b4050808d20321ae436090150d5e03b470390f300163832076c6c10d5e0264704809101163d3c70c8e170bde) (ReplayFast.packedGroup 6 0x45c04485b50baa007c00b88251a7244b404692d501c204f44618cc5261a05b40d448c3895632ac4d5408d822e0c9c2da85d5003e02248968d391942475c8a98017104a192446180f522ae39bc662806504de09a476c930d04e215ec309862d011a0dbc5b38094998b29840518b6727f63312737c117104a34e432485b523ae175400f9153064e230c07a8017195639bc0c7808b01e64c4431c931925b939be08b83270b6a175400f8089225a19ac69c8ca1084a12ac32491d722a610d446181f31cde43b28abc0f51136108421b5153a07a2672896d12d022d453e2629145828213ba662d393010a0232461cd53276643b48878951198a230a896c5b50baa005c26291d70e4134e608b85b50baa019c1bb8133020205f2650d2490f5609bc2da857924921eac3169314981f08c45204b0b89fa13cc56c4089822e16d42ea801723ae19ac41283270c86406c333924b0ac2105412c80b1082e0f8c210823120ae303c0448d39230212c421a8b0b237102263408089195d0d5608091a884b7199c2ee825b0b2d07760ee835515152c2e7d087c319422c2a412c3270b6a0fec8a388250e66127431685d52756109c137826326364d9a883c51d17312c064d781788eff1a743bf488da3064eb457f487d911a2c0427d887c822f465c08b90418a2a454a446c50109e62232304c4a70d3a31c43eb847f0c11301e4ab897f874a288a478c96312fe4aa44b8413791e20e9c5114117822e2aec8208137022e465c88386450cd2301a883d15715193f0e1d28a20826f045c09b8aa698fb147454d4137826e045c9494137826e41047e1864d022e29f463e89550b1a192263ec85d22b22a6a09bd041026e31f48cb487b913a13f443d5041822e28841d289550b1a45127e1c117026e2aca603c4bd0cfe138428c86891912292c634810907e2424c60386491f8608348204117822e166c09b8ac298fb0c941bb8c7d08262d3c82c92c0822f166c09b8116a0b7148c5474117a61e2aa2089c11702260fc482d50c780ce0ddc9ac841315f541060ce82c496d738645b54f7d9c321842796c0470361352e0dc90c6991b19142e592869827125c25580aa97770f8c7c3458f8822131c2c74b17a0822c5a5a9c28f058110b62168f2d1c6244b25a7c3bd077e02aa0a3d2a5154d047e18e835b028e038419f410b823e042a5a6c519169d225681e81b08d231a442a844938d221a2c3054357809a48fa09bc417232e105409b84a72626092e28a8c53191904de09b824b24062a2a125c1370a460d5a09bc1370cd6092c8cb8a871592219c54b8abb09261f0c3cd8bbb0b863e54214809d14ea10ac5524835906a2d4c2818894906b13dc974424b906a092c1b88984906b04dc60991970cce09645a68d4b229e0efc1de83ab1069352e8e58c25074a213a5a6c8671633309454b48359e8a170c9608415015504de09b9196849720d48cb8137130a304c12c85830bd60d1c76691bd053a0c3477382cd04963df417d4137882209641bb8067169a2c641868311026e441a1e3c52312bd04de33386491a960f1c09b836b02ee04348cf51bda37a46dc291864923970e9450d510786ee09641b28415220d465e8e58417232d47562cd8abea3970d4488151b59e92109a8cbd1030b3e2a4c881859f1542167c2948acc86a3166c1a8518d8a3218f48cf8c69880231a28b2d28d15592eee28c82590cce165c5a7c63917761372450d165169e13ec45051658a0613dc4485109944e0e944ad5103956e459420b915aa007013413b411386ee019c88181132212400c011518186ee46041ed8022a007040c801410b8216008a8c1c4fb09e621ea8c0c329262d45962ce8ab2a2b72a3455d91578a522a6a8a7c325073a4b541b748358cce113c18e883506e209641b3836b082e4aba8a4d1451441442e8858a20a28b0e9c4775129882e4a4a891cab519822aea885c3a512a944260338113220604cc0114ca5994a4ada883c1370155440e128821f04f1044e1178112a1f31b648ea50f38f821f543e1879b0dee43e466050e3921217d2869c3e31be9433e34e84a10a26154283cc11d1c1a43927f5c0830a3606b211ac21304693dee28d90789e4314540f681ab1a7e05ea74dc5f31e412d067448df702ae3a9a270cb410c9108d61f18f7a844713847f584c1097e08d411180229ccf072c0a54de18a32137426090429ba7374c6f08e9b02b6399a6f0cdd31bc1410e82181aea18f088c2e550c3823a4b2a5b6cb6d071542e61299066a15706040be81e5029942a6963936ea0d704744ce4cf983a248823bfc51919f11ace83586b30efd429e2988456a147084c7ef509186b64d7a847c27f05ea4022826c59f209942260878d14a10718641b9498b86661eda30bc3e516fa185430b898b0ae142068e090b6a0f7140482650798106284c0d7842923f141de10986b4a0ab16fc04182c4a0a71ac49cf85f6996f10ac65b504da3824502825c0c70625385610980f519392f7e0c98e1487bf0a3c28d808320960f541ef8bdea0974bbc011839725f9410e97b81b0851702e4145503d8232472a249cf41159d0c3e0418a5b060e0c3c28d8d15035e44442498aef01d940e634e9196a06303840a3502da3d6051a80ec4b30f093fae7f58342a0330474625863d09bd405e08e8c4b0c7a1372809c4f51f0d403e2e791169ff7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266410e80a505360b0c24b843d01d617fc1e180130bae05dc13d838303161a4c0d0903302624b5a0c5c6270c5210446fe818f02023dfa0bbcb310cd602242dc830d13320874052829b0586125c21e818b01d7125c2ca830d0b72182c24984230d0e02241e18013014a087433580eb02ee09ec20883831bfa2bec0808131215905de04483c304c205dc77c92a1150e024458c898482ef004c0528afb0b1e073c0ce817681d70f0c318863b065e382407280eb04c205f421b80911df1022e24b8b310726105c0454393861a022433580ab0bba095c1468e09272210441d081931bf9022e0448b31241e175c186819120fa0eac0e683930426243c7ae827f056a022c0d680f50926170c3388f450f861e6c7ab861d150d243e2089212872741f459881cd0756064433f830d0b720b041c9842316620c342dc82c104fe19ac0449391047e483c13e86710f861f043ac879b0faa1cac85285c30bfe3d147ab9235121e27944f8828513b53d5e4ac89691eae2642852cb310cd602241c1830d0b72182c24986870b1f06ac080858ea0fb064459885d7082248722ebc07f0bad40e6213841108153abe79d8eae933326649c84d539aa63d12816c99904ed1d1e18685b9058e0b0c10e92fa832b007c00b922f243a0a340ca80aa820708e411b874702060d0a7d6c6e30b412c5e09a90ac946b293c27e8a3494a3466c58b4a3789fa28da527ca4f0b3629424a2c64d12892cc659885b5128e3eb280bc23123cd1106220851f224d1d1e31d832106461d1a7d6cb311e67190c2da9327140939be08e8e0d19992cc6820864922922cc42cd81368a6b14d42cd887a9ca316dc24e83ef15de4eaa6a9c0891b22166c9be4d3994fe140442f4d35a35625c2686c31f1a4d21ee9e3887a998b0e9c50f4ca1823a3f1c19f8c2388020fc48d84a539f36044462384c1215523e693488f882330464117821f14a52cc65988bb7894e4c4c20a824a9723281422b91a29703108c13b4119867a0d1408c91b094a740f48d8833e9467104481e4a2f945e28cc52790eb14a52cc659888ed11f2148c20b88e89663192451583a7143e105c6864b2b882e10d251dc9b7074e2332502d3b31aa623024f5c9eb11cd213e41583a7109d27ae1d38a1893570e9c50b49a5863e081461b839a92e7233410a89c8813b2bbc04e49638b6a251e11891e725ba18ec11d49458c9e19444f542278a320474971901709ba1304113492b84621ad2487c0890c1628142e1864b0d2d238632488df91ea0e9c51345bb846216ea464c4811f69231e07e85010ce218743e1856f0eb241f243ec5670b2d17262de82c08b03028c189432785ca09d209dcafb036104ce13e835904ed045e1188326811302249118116811b47c46644089822e303c044859d011a04cc4ab4089822e303c044808d12b504ce09d80890b92045a046c1330b02167409d8117011a21f42ce8a7e90fb053c43e891d0ce21f0c3ac83a920fa43f41f1890f108f16f4880408d811a04ce2c0859d0276022408b81330b9229fa099c5810276167404481170b92247442f8377151e13cc61187db23be16f411685d5035204cc9848abd0756330456145c9a40a199c12c847f1bde34d47288d570b9116060448117108e231c464850107520e942c08abe9193022454148c7908e02360a7813b0112045c321856104b248140588d3508fe023419293b2908f0ea44238089022e218c03388f50b7a07b41aa85d4908f022409d8845a2ca2b32348d0070af9088634486908277022408b84170bbe04ec11088c7108e167442288df0a02209460789591352258c4c485c70856232246fc117082e231c423859d181e25c2422cc0f1089211e08b8089118e088409d84170bbe303c4ac89731366211c8978501104a2694464cf691e65231e09d8417118e167442f8a9d1586192c8ac8a7e918f04ec0448863118e140454148c78112045c09d841707522afc431864d074a19c43e187c10f361f542c08b39166228ec461c3251a4d160632686710f821f543e1879b0eb203f483e861d07c6084c2c0857d0b7a18ec499892b1a4e2382110c1170112105c1108231045a230c464859d118d230e08b8221045a022420b88c30b3a237a110c417044216744a38a41132a26a428f8988918f231c1d386491289251e08b84170442167409d853511be16f42c083e310be29fc83e873b0f963e8456148df87520e9432488de8443022409d872d1482045c4a385bd0b020f8c044813b082e088432686710f861d6454190c91541251e04488c31193232432483a7128d1cb63968b1b0a0622024d2c96512b210ac4c648c387520e9432488e0844326945958bbd17024574458413b827619a408b88c3046608845c886d909dd230e1bb806704f2095486348498466088401141058b960412412caef176d187633887c30eb21c9c30e83368b93158433386430b2e1054046456581ce2dc223ec57d0b0218e49cd43278afa17242b18565021504f605080a9095d0236333931d1bde40b49d14089822e16d404486a9094e40e4193869d214a0234321869d216611f47d68c94811b0c442da85d50cce492c20a825904d602340554105820a4392046c13d06d5022608b85b523ae175400b808907fe172c08484de8113045c04680888353019c1bb827c811b0c342da9101083e183423f88488113) (ReplayFast.packedGroup 6 0x24a20eac59f221606e62ce859f1566167c0b2808b011206e441e822920f2105c0f28c9d01ea0d0442681d5122227a21a0c59f111a194433887c30eb225ea0f2c59f011227242cf888d011225ba0dcc59f0112452418f8cd1082e27242cf816520f222343288671151a1f043b0885d14fa049c6b4410b8452327418f8511037240340f284db0ace0fc408582d784a60d020b2c1650112022c4e780890b3e27240b2c08b02ca177416b816582ca1bac3be808b0ada2382463c3e31ef515b6328883d221221ec5568a8309fa19c43e187590ed6105c269c8d709a6134407a83e307ca15b463689651ef6263243dd1ef188e10041f884c11bfa07923bec6eb01162ada375c59f22522a9a359c19d057d059604581650bba059416bc59d0b3e2aca0b2c2d701161acc0b28ab70abf19444ad8a83118e218a0b2c08b05ae1acc47080890ca2105c0b2855f0ce21f044ad8ac515260c5c2ab86a5096e2a82359c2d70112167c49e8aa710ba059420b8955151a1acc53e43539cce24a20b2c85d154e140c20b86510ce21f2c37587c10e561f0c393866b070625545468317024e0d4c7cc823f07561df407a916102ca084c02b82788efb14648548e2f066a1df4115821d25c90b5e3238651011621ec737872d11c208a44be867f063e327407a870d0ce21f0c3ac82d7082e24e216bc2d71636464431f497d811621ec737872d0ca22adc20b8a27158a2a4c5418f3d0aae12cc3c287c290f71944044859f127a08a44a1887b0ce21f0c3ac841712de327407a897b951a26b453e49779fa22cfa4b7c6510ce21f043958a2112d30c6c42e8a8d1b223e624a1cfe32032403419084011fad24f6324914892732a0c6758a928abf22842cf84b9a1be411200ac72b024e3e641a981f705b21b7c38480150abe12e4352479586f607b43ca48f1a15a34c479f418180ce14540f690ad03021e4e69892848e8f2ec42cd8bbc8de719ac1c1886312522a4a30ec493011224f461289ec8c2340fc4ac45e98c760c84191900724dd17768ea8ab68bb705249b084c121c9163e5ac859b16bd0d06147821083cb07942e5423384660d02249ce75160a14044484437811228042cd8a0881f70bbc07d442d89fa13cc4bd4393964613cc5ac432f8b8e2e9a179c3ff108d0b4e3d584bf1991079614790b883ab02244f0859f13b903ee23c85e481172cc404580fb02ef146408e822308020fc411490fa81f72cc418680fb011616e4044866b0bae05dc075418f859a4d5a0c5c1d10f2503ee598808b0c8a03ec0c588170d463f8a0a6c14d2125062e598866b01f60c3404585b90112175c4cc8177843a172c66681091bfa05361f8934481f72cc404585d7169a03ec147821d04a60cac10840fb8822424a045cb31011603ec24e80ed061a402430691d10de503ee0458b31093a0e2c1f7808901da020c28d830d14b618348e8821d1bfa05343a3408b9662062c0bb808b0b72022418685950452175c40b860d058e405c07d827f0b8648a43798671014e1f0c3c9879b031e354c55d859b25122ee20c7d0f5033a32720c5c17701162cc4044830d0452205c79d8b8082f73f444d68b4882ef2cc40bb84970bb645da0bbc089166205ec0bb83c30116191c2dc830d045220f440b9313205a0b1c351829b00ca0d0c00e80ab033a068c20b814903a905ee0458b3102ee16e41868229084640b20bbcb31011608a440b8c9d051e28ca0a6c01f002e4bbc471801f002e06540c9832d12620e840e682b50359022e59880890cd6175c0a3808b09560194960903920b1051e18685b9016208b4075408b96621654045814681f714d407d8c70828f05ec2cd813081172cc4186808b0b72175c2ca80890cd6051c4cc81770426062c4ac91c30299062e109910f1f420e943e18783254628ba0a3cb31061a022c30685db2626175c2ca866b028e05de81c8067165505364c8897712d245344d04147815606442e18147082e022421e81b30b0619ac90786710f861e6c098814d070640e47868e991dce3c24131846b018214347668b4305a64a220a6c0672071051e044866b0b264e42098c1471575022e5988595011604c40bb814d0316166c1d28a37149d062e1d28a3482ef34d42cd899309fa25ba0a6cb310b2a04c404585350cd602242dc830d01d608742eb81dd081e49b2098c08b026205344aa859b12ad05367e1859b12fd04c60988b310cd602242dc830d011603ac10e85d70b2a05341d581770b3605ee554930f158505de55d8f450c22147c553414d881e4bba098cb310b2a022c04489450ce21f0c098814d074a293c0bb859b180d05de524851d148505363ac8089128a25640a6859b11e226520a6c99b127225f44a1896f0ab24072098cb310b2a022c044866b0b720c340758131029a0eac0bb859b08822b0a0bbcabb1e8a45cc7be414d8b720c3424b80ab051a0b0c33f8195073e0e6c0a6819d0342066c31486930bfe0bcc130826302f6378c44d41318322029404489450ce21f0c393866b166216e418680eb0426125c2ca85e9092604c40e68cf9035a03d47578f5d062a0cdc4c24131832202243358195073e3abc0d781ad03ca35b2075d3911e760b02045c4171662022c2ca81dc8117105c0448b31061a022c1e18497053a17ac07580ab05921774211841f085a443a075c423166219ac04485b9061a)) (q (ReplayFast.packedGroup 6 0x2bc3e8456589b21592442c67f225521fe00f8ce890e3009c7c446db81721b6a3b9c033140d0e3e0e08772848b0b3412240bd817a4fb2005c1bb001504fe069813e85ab0b541c7484d950221849ae8a9090934d8485446b58752233230ec457140916ee82a88ff1425133608584bb811619ac1b5c3831e25005618b801518d908be34e91ec8217022c085836b107a12ec097892b089e334408786b5229228ec31e8315042608bc2ab8651188e3f7c4f587810d4a1334265927d1cb10dae085808b06d612ec097892b089e1ad48a48a3b0426194495f44bba47a042a1b5c83d02150a26835811d1c1a28ec26f865107c6209c8a4823122f5042e20b8079811601e4085812f06d616ec737888e821701e4085864880f3042c335822900f2250c21a40798162042c03c81e5a5262a9a03cc5830452163408f89430116483c33687c30f361e0c3e0807903ca40ac7ef8c310aae05ec01c8a19138221543fd84ba83cb289443089cd05122b2203cc08b0b1a483c33687c30f0608a41988a9114ee3f7c8e08a650f2a07d403c417b8aae079208fc229193a0c7c38682d71465042e045810b023e04bc1b5817b0b750dae333831d04b20dc47d2836706d6041c95745bba41e19b43e187590a4e45242b0823124de0f8c8bd85bb074e28647c38a1a8b77239c7c388e88a4f483c33687c10f8628ec41392bf0aae0f8c10990190a4e0e9c50c81e51435149e47388e9203a23620f2c4b326524a7a097c8f3074e289208fc17b023e042c04581e5025e16ec1ba920f14fa2a3442e89c90cda049c3e087611ad104be0f2831f02163834625811d025e1dd410bc19325bd079608f810b011641e422b8217241e19b43e187590ed6149c2b0823124de32741f180f503c9149e18f8a6b14fa25ec07a8c9d0eea060c9218a9a842f022c9078ab515022a4433685610f8649bc3ac8bba823f0c7c333825906e243fc1b583bf023d042e2ca810a82f719ac83c8c3e8217042c2c6822901620a74198858320f2223c0bd884d0f2a212400e8149042d05ee907808b0cda1f043ea8527046605ec2eeca83210229c20bdc5dd210205ea2eeca870c3a2702293c08b241e19b43e0872b0a4e17748408a5712d227fa119c233156d177659a85dd13bd149e579887115b628c414489d88683218427d8a9082f729d430e89be8217191c33f8531045216340858c9d01ea0c7c058870d05ae40f40bd85bf0106149a0bdc08b241e19bc44787c30eb221fc1a0888502f644744bb4885964e2bfc2948b0c8683483c33787c30eb2443444290f3068221cc7e6852916212216907866f0f821d843e1875902f622144f28b09162a049c25b84e890ff1f0c3ac808b10fe23940bd911d21022b6a472cb35160614a458748d78a522a7a293c3ef0a4d224617a8f9e90ff2eb45ab852916ed21ee7ae91cc883310648d8484d845233541908795a0aa296c182829a80f3110c14e80831c5600c44f38078842f483c1e1808b111e085c1f187948dbf012c20542179dae3c8c75f8f2b03ee0b6401c821721ae1b7a424c22920e209941dc47958786022c7468ed71e460d346c8882720911df64d588e48de73fbc54346eba032308c62546cf863a199c1b8825906d6191c0a08d3b25bd1aae85186b48bbb177443f44bb86361e1400ac4bb002919c62a884348c3b194433687c90d621f0c3cd92bf0aae44642e39139270e0ebc87145dd94722c0c1d78a548adb2a048798a8689a73d2c53b42339b22448a0b2cd111c25022e0b2808b011219ac2698233252244241168225273202c44fa88470b7a18e431d83ff200e03ac45c8a83032638d41d082b10ada019c0808bdf251e09e22b6d291053a19ac1c1886304f214042128eb71e1a3c2471280310d9d08ce2698165011216741198b750ada157c1129399108e154c1f19007020217740f68b17030117762ee8aa9139629fc54e8651062e13f425a861e8bbb25c44ca893b248e26222b6c0b124aa14540f68417030204042ea86890a9508ce2ce84d302ca022c044866b070608cc2af822d044a211c2de80eb060a097421082788abf477c4ab4233816208cc502890f016215b492684110abd15b6058856107e6157c2b691e30326401a2b6c25304ea09e410882df00ca0c4a2afd2271091134e0b2808b0112089c49582310bd20d0c07a84d30476041c3558a8307c623f4892850110c5134e0b282310bd20d0c07a892b044e167411d81070d560f8c2698d390b3a022491486710f861d6426b8a7e89a705942f482310686041c11d86ab07c603d449582270112105c907888f03cb19c43e1875909ae29dc543852914f106e6219839a82cb06e404585dd0112022c0dc88fd03ca4a44884816510f62a0c20b856d1526273c27986710f861d643b584d282cb022c0dc81e502ca218c20b86eb150615b42af861c8dd702244e785db0de515b6045910283cb05943ca808902ca41e404581b9082e23f42498ab703ca115c1148c9d0ce203d43e18759068226b4541434191fa22445828fab16890796044808b03722adc47e89cf144e2b144318a8315260c6c2ab8f410966425a0ead2191f9906e62ce859f156607540dc859f02ca02248d18417151a193c0f2887b03da29f427986710f861d644d680f511e10796044859f0372272454681650cd621741c181e514fa44144aa41e58bb6) (q (ReplayFast.packedGroup 6 0x22441c54219875a045c10c8963156a162622b812e899b042c55e82271fc22b7c55a43ad8432045c8d94219802a105c08b866b04322ad4186808b0ca219b43e18783157a15541d6822914b629bc8e0857112222a021d6c66b0f7203aa144ca63085629e208bc289022e12ec0858231044e0b4c04586510cda1f043ea87c30f361d6426683ad0a4f0c7c64e80f51fa22a746938aa4899b2a1c4738a8314fe44e41508c2a875b237c09b8c2b149a23e4150934911b10a2608b85b5128e19ac08b8f33043308b4058821901d5045e1448117075a23bc55b8b9102162acc61582a114990c6e18d8940875b0a2422b81170116187408583ac87730a0c61543ad8aae194409b88df0cda1f24398858a822f0a24328808b075a042c08b866d0f861f043cd87d515662aec6869148822f045c14483ad08ae042c328808b0cda42043e187830f3640ac1f1877d0b6e12749d584291f2a307c47c85cf271d0eb61448b908693108c3064289822e0a241d6810b1566022c328866d0f821f543e487311576173c4348f85069245fc86843ad8116194433687c30eb221744aa80fd06d73f4454d42898512042c08b808b0452194417d81fd83fa19b217dc5570ca219b484087c30f921e0c3cd873120560f8c2dd8a710b1629b2144c08b022e194433687c30f063f7c109902b07c61e6c3ac90810aae16ec4a5885301fa3f44533411780f2045c53e845713d5045e04584bb021601e408b41fd8f9208a418688170b723cec389827504ee170c2118ed8822f08a43288a7d14fe155c33687c30f921e0c3cd87310d6240ac2e983e30b76298c08b8ef3150501e625d898f002900d63358a7f0f4e03ac5414015806a273401a8a9105120bec0458079128a00d433687c30eb200540fe8a8085f7005401a828900f2251417d8a81011619b43e18abd15222ad42aa84b30f0a115c51242fb802a00d414480790452022c4a2866d0f861d644a28a81157a2a4455a855509661e145128c9d01ea3f4454f4289811600d433987c312b200544264287a57e155c4138241842608ee1f185ba843316f417d41fd846217a47de834282ef16d47b14035a41e022c33687c30eb200540bb89c11096270c01a810b21fa24da01ac177138600544e084b3241e022c33687c90d621cc44e5855921a208644e78db50b8a29347ce81fd0b12030401a82868433022c0bb89c3002a270425989cb21a20c54907866d097608644e482310b6a08ec8f342198f8205ec3e14177899a05da0eac14b1a624d849b64177a41e022c33687c90e6205dc0ea8a8f152615642c541d589760a240bb920f011619b43e18759002a0904118821914fe075442f421984621ccc907866d0f921ac43e1879b0eb2156410c885510c6214c7798f86843308c42b58331241e19b43e486b10e621f0c3ac836b04323afa1b5c231150607562f481d48483022c33687c3048229fc55984b30aae209c8e0878507c629b4511849b07160dd2120c08b0cda1f2435887310f8615641b583b91b6a17145268f9d0b12030412083ad14fa12cc3c2828785420a1a1d6c66d0f921cc42ac85c50b1201543588f9d149a03046da85d10f821cac95f87a726e60eb452a43b9811619b43e18a83156e12cc41391c10f0a0f8c5388a2709360e2c22b428982ee483c045866d0f921ac425d8289151e2a2c5498db50b8a293413f82a10d2a0bd44748a6504520ee2144c01509760cc40bb920f011619b43e486b10e621f0c3ac82890ad608c475f8703043229fc2938aa8843315642e98db50b8a29347ce81f9106e030417c909f04311c0e1188a83155a149e67585e924310a26907808b0cda0a2429385c50bbe3ce22c5c5c50b0d149e04587c10f862a0c0bd8ab686d71564045885510c62174259890e86970ea44154177811619ac789838312c605da17dcf630806479a169c3c1047105de335808b002a3c4c1c1920f0cda1f0c3ac8783051205dc1f1902b10ba2a348098a7c85131f043e18a7f156605ec54741778cd6022c7958f130706483c33687c90e62174c08b8177151a115c2934177811619ac78983831e56483c33687c90e62174c08b8559002a4d9c2c585871e6216ac77188f11d1a049c1a588550966434208bc3310bd60a74114830d102e3afc7788f3b00720bec76b871f04821c0a00ac01507fe211c04584cd022d005600a84cd128a022c33687c30f06272c4e689c91b2a40ac1f18fe10cda1f0c3c189c91fbe084c81587c90d621e6c335893712e60f8c4e585bb137e3bcc4e780eb8b720c340754015899a022c00a83ff044e0b4c4239254802b1334045836b1272005432482891272022c266836b24aa005628c89450cda1f0c3c187c10cd621240bb838312ca00541f1902b1252217200ac01518fa2a9a00ac5190cda1f043e1879b0f063f7c2ab902b186200e400a8807240246ba403c83b024e3a1200ac95710be201c00a4965951e2a344a7855920564bac8d7493986d624e449dc649025d24e654888610a3219ac0bb8849070624a2488c3e31fc10dae045866b20f20daa08bc2d3022e4952169c3ff05a611f41378f12921f1e143d345d18ab217442c345d38ab2174c99748ff8b960a3c83348fd91d20ea44a748f39b6a423c52648f18292052c00e80a505291dce057877289c319fc270461789fa185a472c64f171d1a8e31486a28fa3) (ReplayFast.packedGroup 6 0x8da17dc559235e12d454c42858ca2022c33687c30f361f040758117002a0a1417d831b0bd212d435285590162301a30ec3a5142d17a68b1895085f7045c07582fb002915b662c93a101550bee423840307e6089493642859f360a24058813194fe466454340eb802a03ac142856d01d7495408b808b0bba04c4328866b257e084c20b803501d60bea01ac94d074a00d22eec0151f36045a2c5c1ed211115fe2ab8f55042644341f1866f0f861e6c2dd428581160a1449e456d907a0052269cad309ee2b42258c1ed219d11664fa9254885b0fec24e8c7088132dd400a4405885a25ac27b896c830303d40c043c78222060216bd22b09a508662ab857125d61a920fec021061a37f42dc8b52822f045c00a8651011619bc3e187c10e4e1d643cd87d504320f1c28a81ed05ae03d4086810f020226b4633894f07520e948b088e91436084c2de857f212a0fcc54b81fd151d0f1e119851503da0b5c0878101047248e2119c51503da311c08881b10356487c6988409080a05e42e582252619086608b8515002a07b404586510cde1f0c3c1876b043208cc16b86510cde1f0c3cd87590f0603d4087897b135a155c8158fdf07ca299412088fc8467022c00a81170ca219bc3e187830ed6086453e86510cde1f0c3c18fdf0a2a07b411982d7835634c48564233842604340878101129a48e41d28232843314540f68c47022212c40d881ab243e060c1f1902b15363d4453584591f69045e08b821903ba0b5c53d8a8b0966022c328866d0f861d647c389ad07c603d41e382370acf1924266ccc511d90f1e045895324aa0c5c2de90d120362aa216bc11704320b5c1e0c92b002908de11b83c1193e18ec190900706c10b5e045865103ba19b43e1875924aa16f40bd82d7129e0c5c91584d121a20f8c80d8a8e85af194433687c30eb23e1c25983e3078e16f480d831721a20a1e28e8a9c82f729dc28e8a78822f086408b808b0ca2077433687c30f361e0c53d8a8b154e4204259855720563f7c534878507c6084c50f85bb08ad045e3288219022e022c0ee866d0f821f0c143864924aa24f44f5817b14360e9c47442878cda1f0c3cd8287010616fc53e8a8d096645a208bc08b0432077400a811725260a16328866d0f861e0c355411781164a4c328866d0f861d643c185571fbe045c19a8c6d050a134a119c035082208ca142c66d0f861d6484089ad14c908ce01180351432159c90982d68433194400a808b0432450a117d0b7043347bc1f1878320562dd40f240158432218410c80150a022a041178519097a136c1f18219082e260455e8f59156908be00a84fb152208661178219109508be00a850109f6086404589c31382105c903922907c60ffc88689c8843308bc43382191056022c7d987c30f821e6c3ea884f075220ec18f8d270216217a117c0150a0208bc10c8a8713d61944045866f0f821f543e1879b24720c7c693810b14fd08be10c822f10560ea4737883a845f08bc00a850309f608641198511130223a41d48e6f129d08ce28c8284845f005428184fb0432022c1178e6f0ca219bc3e1878311fa162c6fa422f9516263c5ce42198432022c1178e6f10aa219c3288fb30f861e6c11982d310b908ce2ab910d1eaa0f941f182130b76214a117c66b002a08647378c3f0a02140c53d8515045e0b4c53e422f8ca2022c3378a87045e28647f284171b8108be323822f0ada2a0a10cc21910760c5c328808b0466215442c8867096a3ecc86887c310be1edc2ab80b110b908ce10c883b062e194400a808b04660bcc266885c8467146442d84f710ae260490391db10b9086600a85010432459c17982190636194404585dd269a19bc26687c10faa08ca18dc3170635177610c80150a063882142c9811515086600a85030a020a74328808b050a1ff43fd8a7b0b2a2a0c543866f0b8e1f248ff8f470d620862142c0150a0613ec179865101161774142831712aa253c869910c850b19bc2668a8d1bea0a1455d44cd8cde1f0c2ab910d0f6e0f8c26645dd954e2a2c8ed92068ba70a3c91745278cda1f0c3c1902b07c63f7c10985570f3617742dd88f4899b12c466444bb8236042463343b9871638fc07642858f821f543e1879b082e0fc42008ab303fb484c6934117929e252c142894c80f32db452d4015822e273408b8015011612ec085807903fa13342e9823112161f0c3e087590f361f5429383b88ba7045c26685d314750ee646689cf13960ee44db45d388ae2722266c1fd0976042c08b808b053a242c3e486b10fde1fc426689ce8a4f305c29389c083fb045c25d807903fa28ec25d807903fa045c22b909d139107f634e85150c8e08a4298822f061a16e452d83c3231101e608b85d103fa01e408b84bb0216022c11482d3139e272c3268c2b0ba609fc82a41fd822e174408b84bb0216022c169922903fa27222e9c9c7138227245be89be8ba3192451d458b87c640ac8d145898d6a24da266c9d3075b171c89c911904334ae42fa41178432045c562880d1016022c328866d0f821f543e486b10f861d6400a84e5075a162455a91b3021613341188abd150224ec29b8ac9226a2bf488991fd23fe28941d883b3018211ac64e8fb125610eb610c8117158a194425d83ad05a62ad21d6c10b157a08a4045866d0f861e0c7cb83e31fc22a048408a6f14b6)))) (q (q (ReplayFast.packedGroup 6 0x196437984b31b221cac07a8345067e084c18a8ce68f0b2c8459385cd16451d1e46f812f0b8a04da328c65119a91c9e3a3872711bd1d1e76e812e8e573644379937d0aaa1cac2cc88de8e57382c3be47278b3204da381c1190e061e4400a840f02291c0e20885de8d8b0f6408c46b5867a18c433d46ab8142028c2f3466d85ca0c4a328c6312531186654b89c3075e286a2fdcb39223e2cd22eecebb1e3215bc79145d1a35a2cda290c0150bbe148222cc4591c2116de5cd8b650a462f122c5c5991175160645188930a4622fa2bfca11024e2d92293d1310a4321e477e450b81521602266c0a5013e0c4a258cb930a462d6a22cc7470b3a167c5d343cb87962112220c50111490cbe2e2832e885b2e7c45f44099b8e22ea1e5c3cb08121664949440988822e0c28e8b6087970f2c2cc8b6a879711045cc4115968e1b1408a851d16d10f1e27d850315b10f0649083a714b10cde6f4815d02ae38da157d32b1bb90a265bd852916b50a0e2868b3c84833b340ad8e78846f3ab46fc81571d1908ce157920a845f00a4013800683032d6c5bd8529176505960b28f391de217c479a4147960e049c4f141318506241a08bc5990aaa382a046c3ff011901e66558548806b2d7427d88ae802b00d44e68131006a162408b8079002a126c8af4015822e02c401a8015011648a433787c30f36051c9084015802a2cbc03c4147937e10ac4e241318782045e0458015006a045c4e481470aae41dc7aa4117811600d408b8131139216242bf81478c96274a098c589139204c44df89d30c960a22098c1310f86483c337413193921e0c4df87671381045e00a80791f360f1a03cc079006a005441e85d080f3045c22c8078822f04c401a8147022d04c60988078822f01e401a808b0ce61f0c3cd8783139249542ab82412055043e10985ba80f3043c1e08078821f043c01a8117028f271c27e89c0822f00d44e3808b006a495403c80150ce61f2c3a187c90d62053c33587ef0fe226fc0c08147139d043e2048079806a005404589bf1392271c30b89c11f36270c90784f7045d00d608783c1006a2ad403c811706ea00d403c812e822f00d40878079002a142c49d410f806a01e48d941038f061d642b8861909a901e601a8651002a022c0818ac5021e3e6c540811703da08cc2c58d1512b203d433783170f861f2439387590d620cdc54f8213096a44fc03c4233806a045c00a8ac902062b14328808b046619bc3e486b101622af446491fc846700d400a810f1f362a045378ab5107a0f9401a86510116256433787c30f0606fe841933e822f00d40458103158a00540878f9b15022aac27e86510cda1f24358814f101620343e58743030229bc2df81168303120c34a89b50bf611cc16881bb1e85043e01a8651002a022c548810f155607b40c08d1501ea04443378fd51501060601a8a91021e2aac00a808b037e08cc5408ac9030244720dfc03514de2a440878aab0ca200540458ab5078e2a042799080821f00d40818ac5101a202c3288015029e022c27b866d0f921f2c3588743021e29bc2df808316e62a04098d2830029043e4da84830d2a06ec2fd852105a23d0a081c015165e00d400a810f1f362a042dc865101162aac27e866d020629bc08bc08318ba12d454f41038ca200d4335808b002a043c7cd8a81155613f48408ab50206051a087c035002a2a4459780351556148c56440eb9fa2432407a88c6806b03ac00a892b006903ae01a8015021e03ac91e837b1e4103ae0758015006a1944045866f0f861e0c355893c81d7005441e8035806a04c400a84cd24aa00d600a811701d600d4098808b037e0f2c328866f085a194433787c1046e23cc18d9147158508de8a38236885b2a0c18d8a86837f022c08b80eb026200d421683cb016206fa216c3cb150623cc0588a7e85f712f428b403581d604c400a808b006a020c328866f05f62adc18d8aba85f744341f18eee806b005408b80eb0116194433787c30f361e0c01a82fb075b155c886824184823f7a17dc5bf154e45ac54d41bf8ca219bc3e085bf05f623cc54e916b155100d67cd803514f904c609880eb002a12c492a41318262005421680ea8263045c0758015011619447cd84b10b6e19bc3e18131154e2a6c8b58a7c82631e0c0df902a81d700540758131075a142e0f68515021e2f9c0d5930d02f234fc64e8045010a02844718918875b00540758131075a1336328808b2372133494843ad81d62cbc00a4131802a20f40758117002a022c09883ac85f708dc54141318ca22cbc058866f0f8604c43cd894b14e229b480583170a16299a098cb2f0f861f243e0879b0d6204c429382370b8e0bea11bc95b154208dc55f4527954a2b3492f8ac2875b005407585dd053a194404586b514d6252c3fc87f714c629d4337910d0aae0c5c3e187c90f6e1ac42658b2f075a149a35ac0eb002a177408b808b0ca22cbc1448abb156e1336337831b8b8e1f2435882fb919217d2144cd970ece00d2142c3c3002503ae14280eb022e00543248f9b13d613f42664285802a20f40758015022e3e6c328808b050a19bc05887c1026213f44a982fb155104c63e1879b1f360a2409842858ca24f1433785570f861e0c01a84fd06e629a201ac5571eaa084c20b8034846f156425a91ae81d70054075892b24aa03ac00a8285021e) (q (ReplayFast.packedGroup 6 0x146c7034107a086089c9324091820e4a6c083837d02160c7c36b80908217041c1be934f023e16348d083370bbe1d1c1e58f16820f0a5408f8c0f0b1a041c08583751571045e8278462820f085c19e831f19aa041c048c091066e1922083c217067a0c7c08c867f0c8e0244083866907b5041e10b809102160cf418f8cd5040a08c4965810701ea087c66890c30cfe191c48b87750c92074c09b819f063a045c1de84ad214e1a74338433d842e024414a866325310a5610b80910b1a0a5219bc6630d3619e2191d3bb1e910c861ff847c863b2c945748b5b115a2eac5d28b7b08563f342ac875d0eae1cd43b485b3238a490a169d06d1bb1045e08b8aca855f006412e4299964a13fc5c94117957230fc5608a73022e2a1214ac2990217042c2c6811e825f008c36c80e109dd042e0858c0f0029042e085811f025e0c7410b899d020e103c93c412f823e085c9a5812f023e19ac14a82af0c12223a157c44f08690a5608f8089042e3c4a097c11f042e4d2c10b812f052a0f0444742a5952e13cc5434295889e047a09bc31d040a087c0e989a504aa1e3a097c11f042e4d2c085811f133a03d409b808908ae0a543e18759025d0a56810903b174d04de08f831d042e0cf4109808922821e0c46f91490fce04da114ca010b3a27f2113c047032d085e1b8811f81220df4113801505320b4c08f82290b2a089c048837d042d08a6113811f01220df400a8299102e41c413f8229158e44c455c89d1159e2abc32b91170a46170c2e78a950bae2b0420c86650686041c43e4257a77a2ac2113c257044e047c40b8f3b045216e418682c7193a0c7c0ce8cbb073a029c953834904ed095e08f90410c91089e048831f0cfe047c1be8647002a095c11485d70a62089c64e870d21f2045212bc11f176e19220e9c0a5052a3d7208fc09106fa0054565811f01220df40e982d3042d089e14782a483a7024418f811f046200541be8ac7159e171c0e98ac10ab2089c542873314e6095c1d5839d03064ad45514257a39e10ac55141d3823e08c40588256823f02441be80151596047c00a809106fa21e40e983c32262177c1be8ac1157216647934217802a0a620e9c01501220df4565809106fa047c0e982a504fe005443c821708b22f0c5df8bb3142a1564944865b0f3a1d542c3421781220df408f81d3053a0c7c00a8879042d0a961148c9d063e21ec1d083050d65085e1c28015158e2b0455c89d11022204c2cc82170fb21f743c1879b0d621f9c9128f9d121217da10bcd2722261e6c1d983b10f5a3e7485e85f683a70054565857f002a2b0456382a511ed051e9638cbb03a60e7208fc09106fa0054567811f042e051c157832106461a8c28a8411082a008c03f8ff307ba2252157c09106fa047c10b822906861c3400a9131082e104481e8253042209fc19f414781220df408f821704520dec4a1801522620f0c20b86470d3e10d46c68f231d7624042c0833726c2051c1578e88866f0054048837b06fa0d0c72a832302923a2419b815302a237dc753806504e22d9c9b484af263a05920a3c9ef086a005489883c301ea4d842db8e89028e12c42b784d713a21d5c09387d519822d8a08fc11f042d0cfe0c089ef067e445c2e38b650a522e2a19fcb630a522e1a10bc01501220df419f8217078644c420b837d06f6160c19d826f04d609849668e6f187e141210bc091067e0ce43ba8411042d0cfe048837d002a095c89883c306f639bc19f825304ca3e2c51983430646105c0a48c3f0ca10cfe048837b06fa39bc00a825722620f0c2bf86b50686041c20b81490d8a09dc19f85dc8d8b0d0c38692d9042228ca35ace090a9e104433691b100c609da2eec5dd1e463a2477584251d360cda328d25b0f123a222bfc0151571095e18f8c9d0c923ea412b857f0bf7108c2a4457f863e32747d48277075e1522293c52702c605646eb45279bca056c735425784ae3e2c43d45059da639547758df71db600a47f690368927124c7a943efa58e06aa1eec1e71b590ebe06a8b6f24b20c4a1a2cdad04ed0cde2bf88ba855f2da445f812714290aa619b82af1b9d0a6614c88f6851326fc1d78a16832f065c8214091812241041a2831f19aa08141548cdb0462024433e801510f2177c1e090c31e2e116461f845705110f06207811886d73c4c75081591d090d161548091078600542ef867d0a4d0cfe14c88ca832f021404f81968553104408c4299874e28a2048c091063e335432441778f0a17442cf8504826302a48ba412f86d629f2048c119012204bc114830d102e41c413a412f812204c43c8812e82630fcc0bb412f8e0602440108299068a104400a92c102620fbc7fe812f07863b7c71382a911ed04c63818091002a32841a280210532104472883c3078204bc78d8edf067e04c21a2c091002a1e44898412f826e04bc2e78a2b12690246381809100420f74208834507861d1c77e4131966604c451e45218bf644cc594434581220054898934f00420f74208834487bb08a43ca43459b224df49df88e1054a04ba048c3c307a20f749378411081e02441a282290d6a14821a2c3d107ba49bc8a483c307ba0f4493780210822103c38186c501220a64393433f87ca1df2048c0151f8e44c43798619012219449be8fc71b220cfc2cc88e0812313d494c80910c62336a19fd37d0c32) (ReplayFast.packedGroup 6 0xdb68cf836c8d5719fc8a58dbe8447146408e82228d470a3c1ba4691864a326a333c68b0d1201ec46793c88c7f4bcc349448f851a0b0a040c5bf091e02041dc460d8cb6194c50a45c98122256211fc60d047e02444ab8091049f25542cc895a847f08fc1bc8f3b01220994130824f0b922812127cf3b041222e431d832d0d2108fe048860d047e18fc25d4209849e082443d460d84c2199c1328379253a3cec9b1860c8cf31a642da8ca88c1b024430684a724a9183626c860c8ccf024411f895c8c7f18fc11f826504c202448d2854f0b7a211c160834906b23cea31fc091044a469225dc4bb133d17f61bb8014847f02444af808b0c96024411f866f0f921cc42fe886912b117f604889568baf19ac044838289b31f8c01093fc894b02dc8089074885b17b4243428b81b60a2a1f0c11b0b950d5e0458f46866f022c8744297811649aa0f1cae1098218f431c86350c5e19146b28b670a323e4c2c386770d1237840d7819103e6202405085e50c9232440f182c684b70cdc2164137826e2b52077c63f040603bc9a1424b9ec211441f041fd859a42c20d8c1b1035a038c9b5409d81160054333809c820f1464666921f0982041a04ec0150a3209645a68597013a136c5a68091002a18d425f934d03fa32342eb925483fb4d3425e84c10c6a170c04885190c8a49542fe85b903fa443c7d987c9130a1c4c84241978c920a5a04ec01504b202745a6859708fe096c1e883570c6a130426c84010842424c12585190c8a17f413b821d0c92065a1abc01504b22d3428c86450cf201041ab84a50bf919e61e8928708421292332c15902b637aa328c1cd101118ce1008091047911362ab8f510f9e1db43b787530e2a15c42f6844c8c1318a41d042bd842a024449f4217857a085a2f3cb670d5644842f345dd9b9a38b42ee8c7902be37422eece2d1b863712293c527168116de44b8dc902c205546eb456d836215b40d7458da4360e722c3c4df09c618bc3458f928b0338f46f381531cd9131631784c48aff007400b823c8afb02247a3437187fe0dc42bc456d83922022194c6690651153e2a7916f129111c62bc857b009a11c22a8c5cd175901e694180788527207c149913a8a9f0e944ae432986524c6a0d0c459034114160cd82c289af134c0a644d58a32046c7c084de89a7046c52e44c58c7218f465244bb936216644d344b1932e407c4ba44ad95f20f9459d4195969e065223ec1fd004511966fe88fe88c32c2c2694441809208f2218c64b23151066302846088070a3c9c6404f80fe08ac03184010236013a03cd1ef0222100403c43dd8a2a259a1e2c8e320490f069af8efa810302041fe84648767064c1d04337866e48da1d7d16d16e245e21bec0e124ed0dee3358dd508610d8635d805e86bf0f9426a435587522102114c08904510cfe27288e4867b0d7c65e432181224e4218ec09112b508e604887be841f07046ff41bf817e1c1a0d0d02b20fe2ee20b8c78307ca06fa079c3e50aed035e06b80b101e501e60f6807917cd03ce00a80d72496493412c92050a9e1084336827681af0c8406b83ff067d035e190801501ae05c411c81dd0cd2453a06bc321108e0c84335817101ae1a7c079808b0ce61f0c3ac85bd002a0f8c2019397044a0d84633908b0342069c70083b281e70c84423832101ae0054192808b07c608e400e819306920e841d5827f272e18e42a9831d01ea03cc1ad8f1281af0c842de8171002a19ac96e9249047218e431d862d01ae083c210830d2059083e0c983c5228a10d206bc17106424bc492485bd002a0cf41868c09205a083c06b82eb11650cf604586730f861d6492483e325ba18ec31c82390b7a0d240c983ab077e0ef42b68c13078a2d9c1868caf0c1a1a2c2e181ab1e8e03d426b9231163d0c860b88255812249520b8c32104aa0cf40b8866b002a30fc4238403047200742628720867b0954423801503da100c19e8c6706aa10947da433da72e09560488a05067a05c400a8091011619ac1be837b187e0c9432186690afa18e47df93bb0326319c0318427236a0ebc12a827686fb05c4335837d187e100c00a83250c8619a41e0863918ce064c7df43c1802a19a41be840307e60c9433f85150122190c442909916e249940c885d504a21a241088291208d0df600a809101160dee497891d0cde0c941bd91b882e305c44238171067a022c33987c30eb200541f1837d076702442ef808b1e723afc29090c909ae3e1c19a897886fb100c9cb82250c721c820b8c343002a0244045837d108e0054045809106fa0a742b58239003a0d241df83bd1e9210846fc8f131d7e3cd41ac81711dad0ec60868f2c86fb0c948dc867306f71f043ea87c30f3646cc693855e86e318e425d84de81af41c49cb8225205e035a1b0c6430af618cc349434988060fcc97743438122281219fc51906c212ec828433d8b6a190c64a863325b90cde27e8440863b19cc3e187590f36135c29085af1e8e2cd214ac693036207b434f4231813e47da113c07b22a1065e10b9043008a065a10fc63f0422172a0cfc19f1c75085e3739244840b3d242a84137826e2b8a0e9d1851649067e0cf850309ee20ba0cfc83309f6243209bc4f115b9047e24d8f608123024419e867f063e047c1b8866704b2469c7d28a4101c21b3c22792b682332c741f28ae28217))) (q (ReplayFast.packedGroup 6 0x3b442f6848a81870fb4008c011016a02bc0638eca80233b341f180050a2a345c68c80111cf2030c6f8814902d237d42ed84c509b5030e019800b02ee1dcc22186ce8023139c01980110d9601cc22184490d9d0046002853700163de43698c050c02033c7494005801600140618ec7002204ac22184531c3a00cc063817793ae02bc4f9412b9ed2004208fc40509610366033843480233b3400880d90292030c08f8e1d1be23b1c0d18d831d39047e00880d90292030c6f88ec71d92002c3b940d99d9a39e42738005084639e47648df101863b1c016800b0ee638740d1819d1d3a3a4c3f282dc8187107c00240539d9a3b2c0ce8e93036a4552002cecd1d9600440028e79029237c406180531d39030e00180051cf2059c5e9405383764552002cecb1d9a002c0e284e700a637c408f9005018604ac74e800501b1014e02983ec823f002c08f40c38016401472080c2823f02ec3d140539d9a3b2c00880531d3a047c73c81491b0637c208fc0bf08d614e408f8e9301be237208fc19d0dae3872029c0c31d9a3b2c08f8e7909ce11ac29c800b0382390437487010a5e1434029411f8022052408f8df08293038401e81690de5047e00581a30fda3872061c1991d25004608880c326a2004408f814907fe3b3c7668ecb0016105c0bb8f691d92111c70e81a31d3a14fc44e889f0b36228a0bbc86d10ea166c43741499d9a3b2c0058ec71ed23b24222853910d5047e39780c281ab035445588ac81ab166c2c540118222107c0088ec901863b1c1e784c90016292c0d38e1d006611241f386ed0d86275c06340c38016226a008c01108ea10e4010801b23c1004608880c31d3a0fe468b8d191d8e145c25e80e7098a052473c8011018f108c6f840119d9a110c264802d05ba1ae435d90050da20f9c00884e70ee1030e39787e91cf2002c76681991d26139c60280910dc220fc7fc83a51abd002e0638e9d02ee37c476681611c8a066410b8ec3018e3a740bb8df10482072c0058ecb064e125400180c31ab63b0416585371d9a058472287e909ca10bc06a8e1d015e01440a78d171a323a4c1078ec910fe047a061c00b1d96031c74e8327093614dc10b8ec302ee37c41208ecd02c239143f484e501aa387405780511d8a0b3c06143278006053c0638e9d02ee37c45e98240842f031c74e81771be209040e5800b1d96000c10b849b092a10cc41080c71d3a14dc0bb8df104823b340b08e450fd2139406a8e1d015e01447628dbb0187030c7b48e93041e3b2210bc0c71d3a05dc6f88241029e2f320bbc00b08463b2a06ac0d5018e3a740cd81a31c8a06940a78ecd02aa4dbc73c40d5818e3a740d18e45034a066c0058ecb1a2e34642a283bb1ece3b3410b81611be200ec68e82748017002c0638e9d029e035401d84211d8e3b3476781a31c8a05542678e790396066c0d2921f1d2603740b6867d02ee052c0448b07162614a459d41778cfa14dc7498ecf0902000c68b8d1909ca105c276841309d61bbc2a3846b071e1a742868ec91ed20e2c412817704720c9c76840d58016031c74e83d503463912005c0d500163b1c120806481ab03540a780c71d3a072c96a87e900061e9206ac0c71d3a072c0058ec7029e03547db8e451d9a058403243298262208206ac0d5018e3a74194841310410ca60058ec7065239141e8836d1d9a01040b08df087ab1b646f8432980163b1c025832901aa031c74e814f1a2e3464204802107aa0f5c621814d16e1102602583290cd2072c011836d05c602440cc8565041a27521f6c4211d8d0f36396840881ab002c763842104f5002e70e800b1be20d8c06a86ba801738742258033016a3b3c243826d1d6215bc1e68ed10bda002c3a8873d0e960fb42d385011d990f3676784871c3a09b4758844b0d921cf486c9069079a321476446c98d92208a243cecf1c3a112c05a8ec30be61c1c38184868e0f11a402947038e9e03562ec8822818f031c06a8e4502be3b3206ac0d51be2053c68b8d1901c202449b585190842136c90384c524e51bce04881208dcf01440dd846b1af6342483a46d982c23b3236bc44b259e208a216c77b1d25030e0618ecc819f066474e40c79d9a056473c40c382c20664722409385ba1afc3698a44801711b42164003819e3b2c00185391d99000e001800b00a72bbc764400b819e3b2c235800b0ea21d3c68485d900a63b0c06380d1019a387474e8df1004e0b747664053819e3b2c16782cb1d8a014c70e88231d8e353c032c4211be1014e76080cf1d96030c6f893e51d620ad47c1400b819e3b2c0568485088e387406380931d85000e0678ecb08d6014c70e80c3018e031476180651be23a740678ecb015a035402887510e9a3424005800300b5019606780931d95014e0678ecb08d602b403480651cf2014c0e287490e9a121422184470d9f3da47644065819e3b2c23580ad014602840328e9d019641bc6f88ec3004e017436186fb01270924767406580d2033c765846b012601940054093819e3b2c05686b90e9a12142258ec71d9a10846f880270125019602880651be103560b18ecc819f3b3405680d5019e032470e80d31d3a37c401382dd0d9e1aec2ec8ec301421f440388ec1053a30da367c6bb0bb23b0c15c8eb08d8b318c63086928527155c041881909020a4a35ac22d01ad1ace2cb847f204d) (q (ReplayFast.packedGroup 6 0x93639782290cfe1a1452591f5050908a6114821d05b908de13582c28453481c1f884bd09a64304084802304a212f490393bb082610841a240bf846e199405f4219880619220eed21f18ea419c1f0419f989a313c349411393de0cfc5b441119cce152a082d2ff035902fe6ee81631ce1023623f90ee80f347643d54035806a044400a8113011a14440cf8079017e443c0f68c4723de2cb40c884bf076204141078f491f6902fe08880bf045a0db205fc035022202343bf91ef07c6235c045864f017e08a42948b78833f00d40888a970c962a440cf8a8d25c202fa0cfc03515220234045821704522a4a088c11109e62a04046811109e600d404582a504522cbc5414111811a00d40458a91033e1a740888a92833f023467d8034822308a4152408d83ba00d4088809124aa067c1c886b50119067e0cf808b1522487c1f184312219067e27b864f1556487c1f180be811b2a9c27b8a8c806b223c10c819f111e023410c8035151a13ec148419f812219ac25c884106da0ea4116819e84330d041a8829d111e0c74288824d0aae00541a3808b0636192c7d985c70f861f041ab87830f3608640e382d5270d0d46126835125920c6a1a8c88f049a0c741a9851106a2022c48a88c50c963ecc2e390f30f861f041ab88db0f060e1c10c4353875223a41a8c4fb106214a441c431d8cd60d441268557011620d43258fb30b8e44343e187c911361e6c35881690b5a0f1a126c557111e022c18e88a10a32027441a891d1f660cdc3e187c10f060864126833310810d460cf809106a90c762ab888f011614441a888d10cde3d543e187c10f060864199831c86a34d34447431b90ce13ec54b422986363eca0a8c15115722b040ebc5991595054606a8091014203f420480f50a3232240eb815106a210dc2cf822886a31464644835106a6163c2ce8b5486a7146464480d501120e0c1a941d787de167c0eb843687df0fbc114812716a90fbe2cd859d0452075e093858e82a303d406a8091014203f4204808907de054404885d71cd1054606a8091014203f420480f502be05440ae81d687df14641f741d783ae109490f41d78a3232240eb92d5035510962108dda881317449d786dc81ab035445888a7080b167c56043ed9bda3aac7394239809a08e21f3c95901163f7a0fcc2cb03f235fa1ebc35b1b1242421c1c09107050f56044866e871f0244876436d9902035a19cc61b0f8509363758ca11fc2047419c824c82071e0c0818e150aed05de0138176816b02d46b842418c9a09021b0c19b116e19fc31b8fcb0d063f04845862b26310a669e3829886a70d1c1a941fd80563fb40fe434f81123eca193c22d0cf10c1e2ac8fd2815f1d643b580ae85bb12f426b42c9860e123a0dccb4f03710af67cb87830f5a1e043ea85cd2226106c38c85f6852702240508293158203f406a429381121b720c4c18911a90a4629488988497144c4dc4249a5a615ea10bc69d042e129c2a642178b6a2e348e4824b0b6a190c34e8f67042e26bc7f4860a8483194c32c8b68842f190c2da869d094212642a1863e841f0a448e941c18d2618a41cd4189857a280a040c28d010105a62e3851b0b7e0a4a075d36124e6432a06ec4250bc1033e4fa86b4818f256405fc08b221902be25a80ea8037008400d823c81431adc25d40938a264332029c4351b6d00de57f888b09fe2d2a005c64d0c19001605082e5069d000e0498ec7083e3b2c5778ec9000a111c70e80031d3a066c74980371be202ec2868052800b002c01b8df1000a391401480931d8e107c76580bb00b61b0c37d8aef1d9211a476685390909024e0028e45006e37c4014800b06c200147228ecd099e002c01b8df115de3b241e7802900063a74368874507ce112470e819b01ba206a01bc4211d9a108c7658aef1d920014722800b1d8e00dc1e78445099e0f9c39f86d51d9e022c29c850880cb0e5c817400380063b2c29e80bf15de3b2423780051c8a01947638037079e111424287510e7a4cd4766406580063b2c29e81bb000a39142108ecd012637c2001cecd15de3b2403780651d8e11bc0dd800302d2031a001c0c7059202bc0028e45000611dc7668d431cf202ac5778ec9039e4d0406740af9ef21afc05740659d9a06ec0028e450a760194049c029012505a602880b71b42004206ec0dd1d2504ae3bc80bd0e35014e6f88ecd1d960014722800b0052016c35c90051a8639e406786c30df614e423580531d9d033e0028e450396073c2168e9c81870ab416885ef016502be0028e0f1c89014e001848b049217b476187a91da1004601682dc800b00140088e1d0186002c0298ec7015e3b2c0d18e9d033a3a4c0da8537017e077c37e86fb019e3da424284451d91033e23486ce8187014c05780111c3a068c0028aef17ad02be0298ec7002238740d18e9d033a3a4c0da80050a6e002c2118df1005a02dc7fa4053883e014a032c4251be1014e03280111c3a068c0298e9c8023004474e80c31be23b3400589d70d7e1b4c99c4011818637c401380111d8e001400581991d26033c73c87e909ca02bc76583d102ee110c223843f1d9102be05780510a6e1144764820f059211dc62940cf801606f40678ecd1c821b847fc81890a1a114476440cf9be214dc7658ecf004e02bc005817713ae110c22386c31d921bec82b8e0508ce) (ReplayFast.packedGroup 6 0x91c3e187830ae6084c81583e30f3616ec1ba89250752268a096caf1052e2bb2087c08b0c86191c09685cf0ab217145d889b3002a091c3e187830f360ea4815876719ea24cc1f1810f15ed04b63218143025a12d409f41438aa22ea209fc64712b2193404580150aaa091c3e086a506663d52096cb890b9a2e12006c00d027e0334184812c801b04fc12e82710286005412e813f04e2050c13680a70c822b0418685eb0c86190467b80031af201542c28d7d001a35cc0c4824304f231fc1a68d6b104206fc667427989ca19140a480428287188431492ac827f0ec412e8641027e2b0443283d5042609e43da831106120f640a1812d93ee04b21fbc47f18050fbe29986c287b3188431384ee87ab0c343108629079a0f543da826b17b233b42c28d0b08fe30d40a18c6f06de055c0e68cbe87ab139432186450c8e09e42bf8d6d008504fe09f808b079b341c1358d78827f09741d883110612189c10982790f6a0d1c0448d2b17fe04fc9dd812c827f36dc301813f1b7a339416d80b702c6291a1d8c3b1061a190432383c7802a46921ddc6470c8246921d8c25d0c52494212ec26705c2099418883b1076a09721d8c4e507760ec42098c348777007400c86450c8e048402143b58c4e104c9dd80aa87634edc98043898a2a0e221c8c67f19c619221c4c67f21990e1e2e383378f3a1f6c22f43279c42442c04491670c2e0c8630e894a85af02444a840798122468a00dc01b00f104de2308136845b0acc2208006822f1e6408b422596ce1bba0a0c217064e0952023c2d70642190c11285bd064a19fc23885630c72369c186822d058e011c23e814120510c86058832718120c341168f3b06410b5e9cc82d708fe0b5c23b917685af18ec2b0862d0cfe190c93d41a78122253406b8a8302f608e454282470f921ac404483470ff60e9454382d723fe17d42be82cf018211ac0e381a685af035c54185c7150108e6930817a834f08e41da417b950e05ec16b8a85034e4e643168d65066d0b5e0bd8091019e48e20bdc17b002a2a120bdc2d714fe4a2c20b817b14f50b5e54382d714ee361419bcda314f50b5e4e08091129a0c5c06b8a830b9a29f42cc85550cb6139416b878c81af069c06b8213076208b453e40d7870e2a1419b8a7d0e66035a19bc337150e37045408387150a29fc00a859b230e1f0c3e0879b0faa4a247a38389118628621c3ca87072229ec291838687630e441d88015150a29ec94e817a87630ec48d08a8487630cdc82e8a7e872316540d3433781222a0491c8a87129a02c453e85570cee2a1419b864b01160ccc33787c30f6e105c16b4387a53a29da19bc3371509091e123843107a9091e1ea864d01123ecc6594239848e0bfa101ca3f0a020e3a095c645040608e422084de8027004c095437180261b6a05ec013017902660098098837f004c0df436d802643521aac01321790d4e0098c988683004c70f433b80261d2217fc01316fd0bee00982fe854f004c7dd4043808635da0d3c09124710696013818e81d7024493f408f9e9e43941f8918d25ca18e4983406984324bba02bc057054e0ab4699405799de0a8c679404380fa3132004c29d0682015c034800d001211bc047829d15de3c246d28eed06a638a406480430912397478e90f71d5205bc0e583511dc20a7c75e9389034a066c1dd920c80870a741a98e290f3e369400486a70086069c0ce8cab08b61a4c2ff8d751daa03ac75e829f1dc20bac7c88f5a81d705ac0708f29005a0cec37c83f705f603ac10083470f7a3b821a9c29d055a0a8c75e8c3b1dc10d460e59382869f0d1c1c1406988ce11bc57389ba80af11cc747846f1d160d0402b829d001a01a473f43458df20cec454434188de11ac2398f371e5e0f646424069868239f4151829f1c3639dc022c04500d100be0ae802e868330ec968433f8bd60c762c1805981161692017c02f0376016215ec0d5079a14d414c859915810a6e14d8ee90be63c4214dc5ed0bde3b92037c2e11e7621ea036c88d16b501ae00982bc80cb0fb40ac81631bbd004e032880f00de01b400987c30f3620542d8880c8027004c035801500250196009801500ca085c4028013101a30c43ce87c500d70d3c40a40659006203403287c30ed61e6c61888050b6a01ac03783710ffa303440040658026022c03286730fbe13f401a8f9b0ff9019600985031ebe19cc04487f08027204c0098064810f03f453d406988a632aa032c8151002147c4014013867e021c037806900da19fc39b801318360c7461340138e6e3f0433f808319e2019414d8013015210f219fc69b00de01a403680870e6e418460d8d3d03363f642a640878122021a18ed1710d55021e0438ce28637286c16ac3a505a702444a7410387ca185c4a98103143d0b26048829d24a90a461698580841b105c106424f8faa1c3c34b92891785093685782c6841b481c048824d0b720834114840107e212f41278ccd05ba04242a79213051e0a1443d819d0591093e1148014849b08a490383ff041a0f8c3978015158e2b045658a7315722a8c2e28599196d0836048920708020fc41ff83e3049a1cbc25e86450cc236147d183b70d121a2c644841f05ba007410e820d058a068c0ce82852212442c887824f210a25fc1d285c70b32287465b8a16849f254c4ab824f1c2d0a1601192132739))))) (q (q (q (ReplayFast.packedGroup 6 0x18842cb8583029e00145e58c4918aa31045fc86b90d763fdc2ec9037188a30ec0028c49053a0ad40038fc917d6110c21d8c5680e3045409680bb000a190c320864517f635846cd80b9005a2fe435d85d9019a317c13086f9068a34a4070829d191e01c4616838303460d1c3b28ce0819b00b4321864102a2160c20b813b191e054c066413b800a3584347826103aa34a41a380fa822b04b405d86410c8a11dc078811517e204ec5e584cf00fa13ec542413b800a1a3c32186210c521904322868d04c21be41a280e101c62f3c113815917aa068c161902506de0e0a08ac0f1000a190c322815b022a098437c834501c20a7463d8c73059a04ea08ac0f102c605840ad86430c82191462a8c33187200b413080d307ae072c620813f0296124c73381150b3206020a5c1cb027e190c31486410c8a191c20b82bd014227e4560849b0b0a2b9463283a507ca0d441cd8a58827f022407c8417029504ee09d871f1a1201845fc815b190d04ee05c86210c52190417e85ef070602241b7886502b6058c64b89af18d504b605d80050d1e190c34386450d1a36745ff8d631b6e00b405c812d0d8a098469582cd17ea1ae435d86c10bb21abc09d8fff068904ee80280051ac605ac64982611a5605cc6728765068e02e40a790c51b1e139c6028cb9033a302c61787d11a8904b66ce8db701761914267812d06ee05ea096cdb717fe05846ce84cf0ab504560028c49068e0d7407d8c40817702ec20f8d6e821f11e417785e281f70b343d88bf4817702ec002868f0c861a1c322868d0c8e35345f48d7d05a200b413d8d7903fe17bc9ab829d05661104610819f054611dc69b8d7705ce133c0b0813b110102ee00280fb04f5014e016802b19f9003652881d2800b045405d800504e2014c006812d17aa043c96a813e821f0014138812d01762f5408a8053001a4e04087813f979e05645fd412d822a02ec0028053001a04b409f810f18d6056c670413f8d1e30e40d5815325aa31aa096c11501760014029800d0d1e055c0ae812d03564b54619412d822a02ec002805302c6055c0068c8f021f1a3c322864725aa0df2029c271001a03c41e68ce517fe014c29b802b2176426c64981b525aa32e2078c641019b219404487b4800b02ec32081151af20014066813917d2333c34786870c8a1a3432381bf02ba073c1be819e819b003434786870c82191421186711aed001632081151af202ec006812d027e03c406682670006061c560810f0009061e0458d78827f04543208138825b02ec32081151af2003409680f10273022c432412d8272105442840f1999e1a3c343868d17d206fc0ae9031033d02ee06880f11af204b40458005082a034407881150c8204b46bc808b000a119c0548ac1021e000c12f826719ee2fa409f8c1303e635cc29b93e50176436c0c6413f801a1a3c32186870c821a3432380a102a2067c0d181990fd230846538c7f037a037c6a786b903b2061a087c58508fe35f2002c6250c4230d405590bf000a043a096c00d0c4218a40e681cb06d2079c10240f1822a1904132838301e20344310862910124be411281cd06dd03c60f380f10272105462940f18c8207a4560811504ca079c29b8383068e09c4135812d01e208d409f81f117ba16141fb8c03186a3daa09fcced0b0a04fc68541f181764f9435c86c31fee1bec0f842359a4a16146d9813f85ca4002078c6430c82125425380f11b5a04fc22c41f1831a119c04d846d186a3dac8588d2e831b190456086430916166455c412d879a2ffc096802b0bd630d41848c1308ce36c405d818c83d3003411a40538c8219140294115801a07a40f88641022a08d601a8233811636da0f8c4951ec907a63108629046607c48ce823503d213345b790bf1aae00520f4c2330d1e1a1c0f44235846646740f8868f0d0e08d40f4c1e91b5908d631286210c521904266831316de19b485f8433000a21e46ab839b2262364a119c00d0c8208cc1bb8d7901120452119c00d040b190400a8114837f081463f41398c4a18840548004801b105c006410f8c4218a432082e305be0b941b3839b226221e46c9406f8c8a0b24416400d821e0034037812d8c82177c096406f821e00343108627037e01bc3da8413077636b409c84ee80df1904560862904664a5c6b5913100de000c2c28d7d08fe3daa119c641014e3dac43c8d7c840b2fa40ab8cce837f06fc182830b076906fe320810f0c8e469209fc6470c86190405086210c52249c09f82e305c20d9c441826b1a16061610a8ab8827f1a3c3438f6f040904b643c8dbc821f191400686430c8e022c2ef8dbd0a42043c11982df1a0e04b40a18015068e091c6bc87c30f061e6c3e381bf12b2085413282711a562ffc16d90b10e1217640c2813f185d06fe2aa827f0d1e1a3432385cf0b8a16cc81589b315ee10a41f1821508c60ac449941438286173c2e28bb0825b022c2ef8dbd0c8604b40c4c189174104b604582df04fe19142ef8dbd0a420bd4347868d002a091c3e187830f362af48158767183e0f8c096842908c604fe158904a821f0034322808b0bbe36f429082f50c86191c6a2810f027e25645d08bb9176a0ea43258fb31b56248c3e1848102e22bac82a8235071504fe321813f03130cbc5d1413f8c8a14840458647002a091c3e187830ece04b404585a9002a) (ReplayFast.packedGroup 6 0x361c62d838d03463372030c00f1ae600be002805f00a61a3c31486870d1a045408f810f053a00bc79d82bb068e04cc1bb835d073a01846b18d071b1e324c15681c3185e06740cd86c505520a2a030c0050c861904322864701160a4c06a806118f631240ab8199199500be0028641026a022c017813f19e500be045802e826b00146b18d07053e3512087c11f022a001402f80530c861904322868d0c8e043c79d813306ee0d7409a808b025a0a4c06a82c7027604fe2f98aca827700146248c7b0346055c6654135800a003c1f580511ac6341c6c78c9300560b3c0e183531b7a43c46d4846906d9043e00280530d1a0454160812d021e017a096c6430c82022c493410f800a358c683810f0bbe36f208fc115000a017c0298d4d19ee043c2ef8d7c805f190c3208647005e2ae208ac00504c235341308d79011601862f986411595017e02f826117d1017e0298bff01161904321800517ca003c5fb85f3175e20a432380a101821a3413e8bd9022a2b5c10a82c70582115479d8bf302660d742348bed179e0b3c0e182fa80a7017c029800f00c2164c6d88dbd021e341c1308d78821f00ac2f882d105564d5a030c05317fd017e02980051ac5014e02f800500a609846a6405f80be00140298be5001e35742c18cf327ca1b0412c86e3021d017e0028053001e35742f685931acd014e00780530bde17cc2c98db280a7014c2c1800f04b2017c168806104c2043c00283eb0e0a1b0c3dd85931a15018602f82d10b2635f202fc58300a6003c12982590c8e256c00283eb0c86017c05d806104fa0c743a587050e3e1b0c17e93e11a9e0a74014822c80c31904030810f802a1692030c7050d8601840a783828177340c1308d7280bf00ac5fa93570d8208547d64053801e2fdc2f98bfb001e1a3c34386410c8a105c2a38eb2801f001432186410c8a003c02f841f00a62f945fd811504ee02ec2c98417180617bc1c98bae8177003c002805f083e014c5f2811504ee190c320808b175e17bc0878c0280a7017c20f800f000a190c320805319e635542b7808b1571014e007800504ee003c20f80530172017c02e86c10dc602ec2c18593063a17bc6858d9f0ade03c604585a28177003c20f80530172017c02e86c10d5e0c0402f808b0c82190c05d800f000a191431380f1023e0b9c79d81a9057a0c8c249411f8c82190c5d780050d1a191c1608ad71aea342a078c05f001e190408f80f1021e342a08fc599080903c602f86410c86191c05083a500be003c00286410c8609f405d841f00a602e402e86b9202a11dc314864503f2047c1738f3b01120d640d4835d14b20af4078839d0952056c0b1911118d5047e0878d488177003c20f80530172017c02e86c10dc61abc6828d9b0ade02ec08f812d0bde35d46dc412d8c8619045d782e901123cec6a0411f8b06164c2d085ef1b7104565ec856f17e103360028057183a304414f8c188177003c038405f88ee36dc02f8bff0176003c002841f1ac6341c02980b900ba1ae435d90051fee17649dc8d2b022a351438b8d75019a36f42d58da8822b0bb468380051ac6045406482b9185d045650790251792324c05f8e41197103360028d631ed23f642218a0d185d017e007841f00a62ffc0028d630172017435d86cd0d7240542c180bb1a0e00146b1813304ee3cec3fa8d4503ea0a7c02f40bb819a003c00282770b2602ea066c5df001e02ee0028bff1ac6341c6c78dbd017200ac16781c708e60db2038c00504ed017e9ba81f880ab068c362405380a62fc401c8bd8808b068c608402f842a2572007c41f025a022c096847700e202ec1bb8045005e003c07a864100aa2b04904864103ad01561d5868f0c4a188431486230d0e190434684170b2e44c40e0839d05d634c49d2404584c202ea017c0bb04c2003c038814f025a02ec066816f022a047c4fc8377027604fc272840f026a01f46fe8ce11a5206ec0028d61017200a402a805f0d720b340178faf185a01146d2413f8f56007c9f5413b827e360208fc68f082e0ddc3c941158d1e2fb45fd835b00fa13943c940cd801e01c409680cd01ea347c68d811513f2133c69441158c4a188408f40cd801e03d4038812d0c4a188408a8c83023e03346414115801e01c40a78005022a35445f680610d72401409d413f899e362a09dcd431b15045600780f500e218943108115023f2c042cb4115801e01c409680cd93f203d4320817908ee034c04a808b158216146dc84cf1b3d003e038814f025a02ec0028261001e034c0b9816f179631246208c3308ee02e403090c50d7231447fb8095204a31940fd8c44801f01c405d812d001e033434786430d0e152c1e540cd8c42189c277816b1796317c62a8d831871003e038812d0176001434786430d0e19043228411082e0984066816b02e6003c6b08c7b022a332a007c071017604b42088261019a05cc0b584170d1e190c34386410c8a003c5fd8bcf17aa04562a58eb3001a14ec273859f16a1003e03880bb08220984066817302d6012420b8583029e02e403086b90d7e1b0480a8ff70da61abc08a811f001e08040808022801f02e46a08d0f18ee331c9d481b7001e139c1d1411f853a0b2c17c4115817205cc0b58049029e190c32086450c8e08f431981f5275234a46398cc31a1e18041658537023e0a849e540cd8c4a)) (q (ReplayFast.packedGroup 6 0x1240b7802519b201f427293668093190c320864504b614d429281190b4d011620f8cd7008705bc5e9402f883e001405b802f1aaa366c0b184892046360448986c0805f00146c18d6117f2122436089131b150046013800f000217ac00286870d1a00bc6a68043199e12ac6bb841f1ade182c00886c109121abc3bc8d6a80870004007802f1aee072c069868f0d0e1904322868d094e07cc0b3819f0086139420f8d6f1af2133c0459115167500be310862709de31fc013800f000235dc0ad802902fe05f40d18c2113ae1ae48028e410332329a013c00f0c42189c0138bcf17f613bc273807d179600040148641094e2fa40b98bd50a7617f45a84027801e009c5fd800517ca000432086450d1a191c01484e500fa2f2c07092751ada2f1c1638bd9055a129c48f40298c8219142538434804f2fa4007868f0d0e19140b7816b17f62f542a58bcb0a7629ec267841f17e10096012817302d631aa012cc3902de30ca007c001000a1c2a000c027005201140b9800f0d0e190432281a70002316c6d780d501420f745574001801e009c0148001000a0fac0a790230d821abc0128057005e17cc1bb86410c8e34ac166855d053a0f1a022c0270052003c1bb814f0002015c0178015000a0fac1dd829d20461b0435782f9012e0b342528cc280530094002800f00020fac02b802f008a0124014805d0d821abc32380530be63394695815d059a1a8441d40538c8233746d8815d027101260228027004a0014007800107d6015c34786430c8a191c02f804919ba316c6b6834523d2038407182b5191618240ab838e80931a3c32186870c8a1a3432385f319ca1b146b6834523d2038415a8c931a8a055c3734045804e000402b802f001e19040228d250092316c02a81a31a0621c461440498092003c02286430c8205446d84049801e00bc0228d25004e000402b858300a601540248c5a80ab00141f586430c8a0d140d1829d00ea30a2024c64100520d3c07d404580ae00942f98027000a003c00083eb005e1a3c343868d1a56011435c8d4f00ba30bc0148054808b0b34028846b01321e5c19d8d8f1972071482f8c92804f0014017827a804b0014017827b00ae003c0178001008a0094320864712b6190c32280270f6a0d1c0fe8acb034e2adc4318089048e03f419c4027800a003c00083eb00ae00bc0228025059a01c2012c00507d634946618049005a009c0128d1f182a053c22a90231a523484361853f08d2181a024c3ef00b9009632186450c8e0094014802d004e00ac6208d1f182a33b4090819d068a3fac17b4045800a003c00083eb00ae0124039804500ba1b043578302808b00a4013802b008a30f2024c049005e190c32280611a5601dc14e809b0f6a0d1404487391881026e007802f1a4a0124002800107d6190c32086450c8e053c0b99023188234a421386c300fa4d5437d84e508863acc29b848c80ef012401780611a56003c692800500020fac02b86430c8a01dc0a781732046310421386c3005201341e886fb26ae102c04d87f280ef1ed404487391882068c60a8075804e1e2a030c049000a003c00083eb00ae0b3403982fd0e3e342481a9023048a053c03040738c8e2ff2024c005001e00041f58057005e09cc00182cd009201c60a793b120450126323895b0d1e1a1c3468049033e00a41d4818e8093190c3228647009204842bf81a3053a06946104001801e00042134061868e1ed2000c00f17ee015c00085f317fd000602b805f009a01845e38071005e2f74166800f17ee0304321864505fa1c742ec8073043a0004221844705ee4d0c5f94001800a1a34030800f17ee015c060805f178e0134038802f17ba0b3417e871d0bb21c8c37d807305864cf403a831908d200046018bf30b0643c2039c6470c8619149aa844300ed01c6321829d054618cc5f0406197fe01840078bf708aa2fcc234805f00ae00bc5ee82cd0c8619142f9933d08860f448ec406180be013402b8643053a18cc1508be080bf00bc0384057801e00146ae8be507d6017c35f86d300c2015c6a680730c82219432380051a9a175c6b14073800a05ac0b98d6118f623ec6654057801e00146ae8be5005e344c1f5806100e6001460e805f0d761764684868f0c8619140d787770fda05dc05a829d1aaa110c6ac83d30dca476402b846b068234b46a84073800a31240078d5d17ca00bc68983eb00e602ec00780051aba2f941f580610d0e0f743208aaf000a3534014805f0d761d140628c7b01b603fc6b080d589e201f2062c00502de358429f8cca8177005400283771a9901ce030864110ca0014624802900be1aec3a286b900a201cc63d80db01fe02840028d60814313cc03e4073800a312403992d509ca01f46b04073800a35349c080c507ae354416c809880c3017c35d85d9000a018462481611ac101860a780050c861914323916d00c23074013882300e6355422186de80c3053c3228647000a49d40d180e11996055c63d405f800a190c322864706c635543dd8d4f00ba408c6798c1d0052053c6248d4d068a45b404186de80a700bc007800517ee34946ae8d0307d604949dc402f80a6003c32186410c8e00bc6d880a1011602ec0c28005001e017c1f580530c8619040178db100c202ec3dd86c10d5e09846ae86450d1a191c09682c705823cec09983770526) (q (ReplayFast.packedGroup 6 0x47b34017925a0fe404892550216013c010814c80230244710400f969e1a42002c9b5000a06ec153400d801a003c94e8aa100222a6c55280eb002e006c54e859902d22a7a00dc417001d005e006800f002e2a64075820d04724a74550801115362a94533848307ca106c9384017801a36140074011812225448dd800d001e0edc34485d5003e005c7ba8859067a08e4048895101fa19846b28a9909fe475c00d929d0162177c0978e64801f2a945448011001d006e006814115422a942e38a9e80230034008833d04722a940a08aa11512145434d928b1aca2a7433185cd138a006c42c811109ea049c2ef8e8e803734040064011801a004400d8d0110b1006e00680110cfa053c006801115124a2c34d851515362a941bc89c50222049c8208a9d154217342cc85df1d2100465528a89001f148c54c400d954a2a8c00a800d07520b5a006c0910bd200344758047064a2a8c12387c10faa1f0c3cd8a9f1a4e2a7454d8a9f1546091c3e1879b0f060224325800d013a0eb40d3876714cd003655180eb019e00340078091130d003e5518aa50c96003400a82470f921ac43e1879b0116003c0088091131a4d1c4b04011801a1722007caa3154a192c00680eb002a091c3e1879b0f06022c1d685c8801b2a845518aa50c96005412387c5074a2a6c54f8a1d0b8e0c9419b40098002092a003c42714c2103420540058182076c2a040018002108c000806700121a3c34386410c8a001420b8415001a19c46298434800b000400380050d0e1a343078067002200243218641001e359c6cf8db31b7a35f42f980f904de2ebc2b78d0a801f0024322800100ce001c00286870d1a183c32088790a4203e42808d63117a36c2004c007000a1a1c346860b0012001c00086430c4a188432086451b6e019c0a48d7718be09a42cb8150801b001c3128621264900260008423000e0014343868d0c1e188434786271b72358427785471b5e17c4422400780020034137800700021904322800900fa13942118f6501b100266db8007001200042118421001e009400286870d1a184c3208645099e006c59b8cf30be6340a012c07d09ca0014343868d0c26002400086410c8a35546cc85f301b20f7439c401b8c86190432284cf0ade2c92007c0050d0e1a3430986430c8235840078d04800f002400080050c861a1c320868d000e35846828db708461084309800f9b5e366c2f9856f175d001e00080050d1e1904322868d0c8e003c00d82c7000e06c401284351196079c06693831ec9009600086470c8a4dac00e916d007a188409740078d1a001400d82c7001e002434786430d0e190432286c5000e247c46586a9082e249a00dc6410012003c43280050c8619143468011003600940138c3d0ade2c9414c84f50d5201b420b85de804f000401d868f0c421a1c32086450c8e45b40d1936b003a04bc2a58434804b000434786870c8a1a3436281a3029233940ac8c92803700043228c550346052466b8159190d001e0028c3d18920ab40034009801a006c012800d000200241378175000a1904322868d086a01bc9db82c7058211fc1758c00804b00042118f648037000400481750c8e175c6db4009801a46540048645000218843208627001e00940a484ef01b236dc0448204801303d48ca86450b86001432186470012006c0138d6119c236bc06081bb08d63e3453d895301fa077c37a86fd0df612141f2881d172a02f47a240278c8a133c9da8a7a804b1a3c343868d0c8e175c362401b8c8a08cc9da8a7b0022028462a401188420002006c00d0002019c6bb8d790002001432186410c8a10d420b84230e160af2007c067000100366bc80051a9a00246b985f3233a19040458aca8013108c000c027001e000400286870d1a107c305800900220bc40068c871aaa366c0e284e70172304c1d181d101be32b2006c0050d1a1a1c30582f10c42189c2778497093a129c2558095182606cc0e88f69001a31ec6b08ccb19463564273853b0505003624e86271ed200b431084ef000a1a34343860b17f21ae4802800d191e33846d28cb502ae11bc3c38371068e1364694400d8c8a129c24e86430c82003409b83e501ad00463108627001213bc007841f0002127425380110c861904322801b190636046c584e7001a00a409b83e506ee0054583401b8c42189c00484ef000200143468687001e182c20f8011004e006c6438d551b3602e40ad8029218a0ddc26c8d1e8037000400780270012071c310862709de12742538051000a190c3208645005a006c6db8c931ac6139c0ad800d026e02e416783e500b62c2453d86b90a4a0cea00dc001001e0024310862709de127425380050c861904322801b18f63584273800d026e0f940458b068037009c0168001001e00240e386210c4e13bc24e84a70bd6190c322864701720b3c5fc8e3106da1b0414e846f0dc60cfc00d936719fe15bc0f24009800200143468687001e182c2558489000217ac0078027002212ac25380050d1a1a1c305802f0012010c6694009800217ac0078027002212ac25380050d1a1a1c305802f0246071c022802d004a358405c82cf26ae00241b640258002003c25384ab002200940218ce4804b009c0008005001e127425384ab002200940218cca804b00b40e381230bd602e41678bf906da1b0423786e3067e) (ReplayFast.packedGroup 6 0x10ac25a879d250244f48e740d58a3e0032068d3871a463302067c0910131033619683b28017002c80740b5812202d2003d039000d031e0339368818b01ac02bc0570009003e0078ab88183003c08940bd801e093a05dc00f158102d6007854e815f003c25640a1801e2a1204ec00f10f1026e00792568133003c8d24097801e169a04ac00f0a0d024e0078b06811f003c557408b801e2b2a044c00f15a902060078adc80fb003c5394079801e2bd2039c00f12b901c60078ac680df003c4e8406b801e2b3a030c00f15f101560078b6880a7003c50a404f801e2cea022c00f166d010e1cb9072802b050c0c4400f80aa1464048800f00860bcc0278045002a442c0a6801d00420874147820f050a45f40478f490332067411082c4808b003402a804305e6011428f805280ab010c0678061001e217402980550c9601ac8ac800c80d7003c53e40618086033c02a83a5001e022c5108abb156a00541928fb306ee1f0c3e0879b0faa349c55982591f4e456a021c25500c2192c035821700aa02440458fb30f921f0435887d507524a448c987e1008501868db805580aa01bc04880cf2371015603780cf00c20034048895b011625647d985c7052e1f241ab82cf0a5a14ac358924111821fac0608015074e0152037c091001e2552030c091001e018410b85150d3a01bc016910a80df003c030821700f10186048800f00c22552035c091001e468a030c091019e495202ac2ff068e2fba029c00f157501160078aa68087330414b80552481003e00a82470f861e0c0448043008a003425e806f00c2084c0358015048e1f0c3cd8043008a003431e86390c6a18bc007806f0aae1f3413f804f00a501ae0228043001a12f403540619fbe15dc1f1822307ce186c07a8f4f00c1014e2e5825100a501ae002852915910186002851d1555011600a804309a6010c63a8089048e1f0c3c183e30ae2154c048902b12b23d6402183f1210e0112007c043001e01bc1068a7514ca015e294800c808700540078043048e069c02b87c501220c841928a6f14e20184325838680af091c3e1878301120dcc30a805680c3010c0d38089001e2b3453a904d20f60a94035886680af091c3e1808907ca05c404880c680ab0b3c0e383548087022412387c30f06010c109800f00aa03cc04482470f861e0c7ef8a6e80ab022412387c30f06010c1098fdf1501010e03780430b2a069c00780910ad60c9c1c2805700aa003202bc2470f8602240b8810280ab091c3e1875906f63f444a580fd10a501160228abc807b0fd401e4043861a06a2007c073002a091c3e1808900de16fc335851b0106003c68a81af0086084c1b08055093a0e2c1f180f68087146c04181af0b7e0c3c02a8fc12119003e037801700e2005412387c3074a020c039879b0eb2022433580f50202043430d8213001e0184021805719be1a7a02bc21320aa09fc52d80830a3616fc24e8057077210a43518c1f1449003e0078005135a069a039c01700e20cc400a82470f861d64044806f0b7e146c041807300fa03d430d821320aa0a340409065077e069c95983e326060032040c51b03260eba03ec325002e146c04182470f861dac2df8d15035e060c0c8800d00ee03440d381b903e630342488f7680ef06440c980830b7e4024126808080eb03f40d34073802a091c3e1879b011201bc03883a50f0601cc32583ad144901ce0388015048e1f0c03783a5071e005c3cd8783011228fc10180fd0b220eb452f4071802a091c3e1878301220f9c109879b12b201bc2ab8089047640aa037c091002a022c03791b90c9648e450282470f861e0c22b91b306ea155c81587671fbe252c265898a80df024400691b901163ecc04587c30f06234c92a8df50a5223f2036c28914e901ae482800f802a01ac20981ed089e07ac0078e2080d707ac2278413001a147c007910e80c31a14341867f21163f040d6405f823a3f843758ccd020e308c6a5403d880e424a01aceff0a1a3a52002c2d3000a01842dc83a5143600f40374005806a270c9308004806b00d45458515152e01b45468a9300c20a7402f8a65000a1ffc9458d65151e18bc2cc806b07c60f9426d81a680db01b4037ca8b006b00d4006406d80c216f400283890635018647483a905a5017e00680050122253c1d488e90b7e0e9450d867f01262a2c01ac51f152d001654a80050f86091c00a4005952a001442b805f23de0f8c01a8a8d01161e0c8158a9080bf2a5401a8a8d011602444a781a7152e10c41d48fb311d21f0c3c1879b02e229941d68a90806b02444a78035152900160a7866b002a017c5468005034e30fc18d82470f8602248e08a65001a02bc1ba400580be0014546405f8122253c01ac3a9019e23a2002c66b006a0b4c5488a9500be005412387cb0e861f043ea87c90d621f0c3cd878301120b244748a8b0ffe155c8158fdf07c6084c16a85bb143629940028a93013a2a3c4618a96800b1a54701847305a2001202fca95002a022c54882470f861e0c1d4902b1fbe23a41f1821319923d3c02783e1074a094447f8a1a8003000408b405b800203ba02bc00108310156000829480a7000410f4049800214c2022c001250d010e0008900807b0004973403b80020392017c00124f500b600091ec8053000487040278002082a012c00107b5007e00086048037)))) (q (q (ReplayFast.packedGroup 6 0x9ac72180870d723fdc0fb8271070238cc0748e53011219441484089800200c41bc80870d72401471982651c8e09ac72181f71fee03a47298e5f252e07447208e38810f021c01882711b9609ac3dd8e42810f000401882651c8e09ac72181f704e2372c1c080ad016e38f45e68b6725f22f448888e331ca638e4140815b1cbd0206000803104c2390c1bc823f1e760e940fc8e4880fb39846e580b90ad6397c21383f300f638cc0ad90230d821b8c07880970b0617bc9fd8e6280f7397c7338e3d00e2152429d885a80f300040188379070201e49638e39084e103c20983fb001a10e42868e5a80f3392c6e580b91c66000433084e500620e046e58e5f1f26056c34490230baa1ae48028c051c72064c1c7407387020002038c16302c238f2037c0010f224d4400086ad252a019c316842714c24d9c1e880a901461784189939901da0bdc36f90aa80d7019c5294065a4c20002018c0010cfa4d44032803100190196000935100ce1ab49308a6126ce029c00689bd01d606649764031803a00040188df3029e4d44032806b1d02056c786406b800249847334065806237cc0328e9e8063000404880311d3e053c786815902be3a0472780e126d6002c9309360806300040188663029e02448d0803326d205b40e6836506d2096419285e7216a443a019c67d000100c6000867d02da3a0401881a31c9e055478640319c4600c401984211e0100c6711814f26d2073477b806b0006098c1338f0f1d6a3b940778031059e02cc78885eb0b26179a035c001029e4da40e68ef702da3a041a687911e1a1ab427385e7216a4d444f8406582c63c32030c08712a501562c2906310ee0162029ce8709ce3c52027c53b1e29011e44f905b116901162678e4c803b00747f888a4803b14a400e403d951e27ec2918a0a804f13e427a8a7a804b001c8018426803b147c4444001819e000405a401b839e07240bf400f951e14a4883400b8122002c10680988017002c644868b076d002e3309295253a0834048833d0cc2002c25e83b71b0a105c340868b082604ac525842105ba3f140138277099a4a5c7b588091f6e4e34007838f017e01942938dd3002a4df42cc82150c21003e9df8527071d002e048926104520262000c0710016006c02183ab001a06440c18047001e000494b9009003a009410680c100fa10ac03585c719823f3c7ca40258aae009200ec08f0cfe012404540018016006c1ca808f0086064c006867f00920ef4062820d0cd2000401e8045096a0072000c5150b7e020c82a80011bf900f6062820d008e003c2ab800b001a060c012c04f0b8e01f421592810141006e006801b041a014c00d802507364e3431e84d6804b023c106800b001a06440c1867f0092011c007827f00e2155c01280790f421d047a880810a520182012c28f051a16fc04191bf007a3dca00dc00d00360e6c038828d01e60076023800f0aae002c00681910306023c33f80490142035c3e7928100fa10a48df80ec80370034079808f00160e6400681830cfe012400d80710f5e1db47a8807d20120bd404580d70a1e036c2fc401b808e0c7c0398325001e01c42ab806b25b601ba005c08f0a2a19fc0248047001e0034005839f21ea41941ce827f051e0c5419680710aae006c03c879d0eb601541068025003a06aa02ac0c10ebe014e25b8004804b079c0f68145062a240c04d80c10ebd007607a80a1096a007200dc5150b7e020c7f5801b035e07b47b983b923ca2dc200ec35f00f9002e012800b09aa00740728284803b007426b400b8016023c28a867f00a616fc0418f8f1fd6024400d81af03da45b47b98fe71f022dc4498847b0329014e1d5800d008e003c02980af00f60154038407b808e003c1f2807c80ab02242158529239e01ec0494053811e011c006867f0092003c0298325074209fc038855700f21e743a9875b0aea037c98181a680a7023c02a81ed001600941d58cbb0c620cb40a284ef00a501e62d787cd00f10156047800b145a023c28a86f100160eac498840f00a5002e01283ab011e1454023800f03ce0efc67c86f100aa484c14283a1021201c413f805300d6002c03dc41701750156207802109ae014e006809b0182023c33f8049008e003c038855700a60c543db87d9011633040354053808e003c0388557001a026c060808f0cfe01241d0827f012201cc03d85af222e1e7402a92ab00a501ee06b8070804b19fc04785150c5e18f403d81e70de23d34012828480f718f41d0827f075619fc0478049008e03dc03d84c3097e1044038800f0176027412080bd222e1e0405781a080f7003431e808f01ee19fc024807107420a3c14680e700fe01ec2e580ab082a02ec04e80f900f9039e28a81ad035e07bc81283e101ce104c26340f78c7a0e8414685150b7e020c1ef91bf1f023dca047c08f0019037e10980f5066a3274039408f811e147c035404f80c2013c05780de808f02c402340d78116171c0354047801a011c03889f50176027403e806b0a52035c07b40f98142035c03540f7834e083400240eb81d63c1a079c4b5014101e603c85c700c103be7118ee5055a3ad2075c50d1d2d019603283ed1d1e055c6fd40e58042135a06fc4b50899030e10380de806300c406140df84a2082206dc481085203b206cc55709a2187c3ad8315070d035e2ac8653060e) (q (ReplayFast.packedGroup 6 0x144340804b006600c482a403d800600ac02c805100ca00d45b392f900361a2c340868900f247ec0698017010644440d78091093e45b401982c720aa099401883fd1426351c704940a806345b40288681005600c40904033800600ac135822b1bfa4024018c0690ad200ea013c0511c41006e04891f300350086028868b007d006e015805900a2159a00ac0730005004e28f910e801f003c241920314e9003e9018acc8007003c018847700363c4c00a806500660284047809d00261ecc9af806d1e2a3a0c0018585151e00f409380468027006c7898015002618c4032803301420084047809d1df2009c0a3839b1e7643bc7ed800301263c52013c61904ae4df46c885230b322b3200dc0a10066017400d80151135006e264802709fe2a2a00ac0650142005403389bd001e00c404e80330462027c0528065002a023c033801b0bc23fac189405d834e004c317805d0d16003c0188053883e136a027c0510a95003e050806509020054010809d006601ac0078053009e216c0408aa70b322ab2040c3c106d5013e04e80650902003c0298015011e385c75281310f6601b40018585009e3a8a036c3c301861fd2029c05d0d160194240806b03aa02740478abf151e01b42ef805280db0194240806b00660054047809d00da17b41b5406d890222c444f85ed1c2d003e019808f001a003c019806509020054010808100da095c6c885991c2d01b603683ab002618c4032808f013a0212040c00d00da0eac009863100ca00cc047809d010202161cd8f3b08421f5c13d91370a150206549806f8a3a095a036c00d013a0194240806b00ba1a24345808f26ce117400985df0c5e136c21383ab00660054010806d010201bc7818f171e16385c5cb81e081030eac5668ef510e6009c002406f89020a6c2f6826d1d723c14751856f0a7e3862036d2a11e263c542f68acc808b130425f84650c9100fe21790a8806b238c5e84015811e0274048805d00660284345803f01024be45b3801501a647ec8888017010606bc8b6841c802b023c01980a100ba004c0408b67001a4be40328e67013a179c04286890c6200fc037802101222984065911126ce03b40568421083a00d48b680af002a14841f2806d008a3be2057cefd00a61862040c01301020216019806500ba1a240098631007e01bc047839d0736072479d80c7226d01be1e188e30262409419485050b1900fe0328033007e19241e1403f80de004c318806501420084047809d06860e6c1ce8f3b1a62072401f82750a161f4a01fc03f0c6501be0198b67011e4be4032809d1ede024400986310bc2032c5e89111073a2812010c08f013a019402e801300661a2431691d7273215e4124802110860fcc803806f00d602145b392ef078a0332042c065013a023c01980130c5a4e6402e86890af2210c037806b244609242bd868b012202bc471808523d102be009805d004218b4344857923ae0d22049c585007901be09e8fb901b90086009862d27320d0a00cc91b12bd000601080190ba6000410c85c10946024a035c06b00dd02b628c800b083a1f5c25f84da808714640d68043057e1922000c391000102a664880008147078c00040a1a6a2000204ec7910001026e7fd800081333f7400040979e3e000204acbc10001024e90a8000811f1ab4000408d9aca0002045cd85000102269458000810f4a74000408186fe000203ec3b7000101ee35e800080f319dc00040719f46000202ecf71000101667c9800080a31a6c000404d8cea000201cc663000100de33080008057197c00040258d320002009c67b0001001e0008031002609bc72182691c8e07dc7308007253a00ac21084171cae00e42b7821b0dfe3fdc85080248057004c210800100561c4438280310026001c0438e4b04de390c20b829f1c924a747308e57011a15bc73185ef012d00ae0008031002609a400380871c9609bc7218417053e392494e8e471cc242840468e628027001c0438e4b00f2109c009804d006e00ac14e86330542392201bc001000e397c20980871c96372c05c8d8500620e04811805d02b601c41178e3303964be4600402b8002021c72580310026098472382cd000e105c94e8dcb0172398436086af05fa17bc012c5df1cc5004e0038417010e392c6e580b91cc2390c13b802b00ba1ae480a8080800f3984000800700620e04009826f0842390c2c38e571e3e15bc72f8037004e2172009c0011b96014400380871c9600c41bc8381004a2984233847f16ce04c47318e3d1ca617bc0094025800210542c180871c96372c05c803106f20e0472f807b0cee38cc0ad90230d821b8c02c85ef1cc6136472390c51bde394a003c001000e4a2c01882691c8e09bc72181f71cc24d9c2108e5b1cae15bc1e78039004a1c2436886cd07d2086c2219353053a4c32012c001000e4a2c01882691c8e09bc72181f71cc2021c1bc83812142398c9fd847f17b638cc0748e5305e2463c3d940078002021c725803106f20e047fd911b251601f45308025000e02a415740878002021c34d91c6810f00040188e6104ca391c1358e4303ee09c41bc8381010e1ae435f90051fee1b548508e630112139423f808b1c6603a47298821052230140c58e38811713946e58bcd1c7a397c038853b01290226000803104e2372c1bc838100f6000401882651c8e) (ReplayFast.packedGroup 5 0x3e00081a720aa00341cf926714d1002e0008657034e0cc418b84f509fe0014045807d155a1a247108b9d00162a9c55585570d4a12d4006400b8e1e1f542ea9399065a154c0688aaa8003003c03d80010a22009c02740018002009c008800f0252002c020814d00b20cac10c80390c5a006c4718131002600ac65882110086029415b81968017007463a4001803a0044007800b0a32016426d8c6900720fc4000801714c1000600e851909b60fc40078059007231a40088001002f04c403440018002146400780590072005c0088023014a00b4318867f10f61dd400f80328047003c00880590c6200e465d4017801e01643188039002e00441188cba8003007428c84db07e2003c02c803909ba31a400b9223004e00440718023005212bc47180008053003c2708010803b003c014401180ca004429b801d002a2d9c00380ac803b00441e1801d002e004400586190a46017c887401d803a3a92013c519001e00c401484da803b146400780590c5e014a008c01d00221444013804e805318bc02c4027800e11dc056401d812a0042007c065003a00fc00a802f001e002c048800d004e0f0c752851d0c31007601783f1080201943458681003a011409880ad008e137490981090051011e0328045026202b401783f10802009431c84c10046030c6f780a8808b00bc1f8840100a201a201fc41f005f1a2c271811b0d16136c028803f084e00ac022868b007e109c01584db00260774005863d0c721a0400e8025008e029c359802e808f01940488015007e109c02883c3001a002c9b480471d4a3882023c06f0c3100fe345801509b612fc26080510046005c0328025046204f48fd847701560f240648219020900f604380048077001c17585e717c601448e3403380ca3db2018c015001f003c1f8800b000e107404d8b66801f0fc40058007001e107420f809516cd000e11f8002805709a4001401d809a000a00dc2710005004e1378002801f05cc0014007800601cc015805900a22d9c97c801b0d1601e40038b4d001e137405184bf00fe424c1299376801f00ac02c8051000e068c5b38b4d25f2006c340868900f21794208800e800f000c00d8091005601640288065006a2d9c97c86810d1201e400381a30332127c8b685e5001e18ec2c6940b046e422a007c003005600ec2cb8dfd04ca0b1a003c02b00b2014497c8b670036019401a803d006200cc33391110d1600340d7807f082201a40488079082e001c0078026800f001c00e801300c100ce00180b104de08ac81c403180a24be434586810056020c1c580ed07a600c42b681af14b640240e4807721ba15a402d40318122))) (q (ReplayFast.packedGroup 4 0x6c09883290f66053c1a38e67003a002c746401d829e0d1c733801d024e253a00ece7f0bde3a3a00dc14f004e007c1a380131cce002c7444013804e001c0a7801f068e002407a808b00fa00d42f380210b6e103c211801b002600ac0318069003a3c8c0b28f251d760154769401d803a254a013c0270053022c9194027930a007c1a3800901ea053c02885150bf604442ee401f80ca24da004c01f01160244004805712bd007e004801e804700040d3401f812248ca00ec00109fe459a00bc4f50009002e0488065126e049c002400980ca000400b801d0116001432a81a709ea12cc028800b0662273c1d28589136e19fc00489cd013226fc4e483e501b1007600b80d5001601944e340178016004603289d2801700040d3800b000a049c32e84b309ea003e9ae876309d1002e00081a70016022c55884ff001a3f4425a8757082e4c2c8d78ac28017000432b81a7062e0cc400587250eae45841098fcd000a00dc045800f09fe01645568b9d0d122aac2e3800d260612d41f18097154e155c2b790530d8d003e0008011034d002e0008657034e1d84005800f0116001409390e6801f03540058aad155600041d28a1f06621f5432b81a719820eac007821322c21ca439d80119fa20032007cb9d0e1e1da4007827f270e1bdc2a99397154d) (q (ReplayFast.packedGroup 3 0x22455f80710c5601242af4007804a0002001c001007a001c0018001002a008c27a84f10012216a003c003000e0004012807d002a219c44380098b2a0d2a003c001004a01f400380030046001432d84b3024e003a003c00307520044000802500fa019446680050b2a148c4e34003800e254c8208001802a0004433800301aa216a001c08b00ad00060488001000601d400440038052000a003d2530019000e4c2801f000e0eac0a78347003214540ea800b00ae260c09380891352004c0a7808d0c623a341cd8003007639ec2c28e8e8027145402740078026001c005c001002e069a003c01f0026256c1a38027000e) (ReplayFast.packedGroup 1 0x91000617ac00040038002021c00280090006001c1438aa8800f001c03d40098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38271 : (runProg 6 (evenMask 217) (s38271,get4 s38271 0) p38271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h47 h64 h69 h78 h84 h96 h99 h100 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z5496,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1753 100),(R Z6024 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2913,Z6886,Z2913,Z2913⟩⟩,⟨⟨(R u78 Z291 78),Z4865,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1027,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1027,Z1027⟩,⟨Z2030,(R Z6196 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3195 126),(R Z7252 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z467 78),Z5268,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5756,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2258,Z6380,Z2258,Z2258⟩,⟨Z3489,(R Z7743 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z598 u108 108),Z5388,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5829 u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2612 u116 116),Z6570,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4683,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),(R (R Z5515 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 (R u99 Z1848 99) 100),(R Z6062 u28 28),(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R u121 Z2949 121),Z6986,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4886,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1078 30),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2070,Z6248,Z2070,Z2070⟩,⟨Z3317,(R (R Z7451 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z490,Z5301,Z490,Z490⟩,⟨(R u121 Z1270 121),Z5774,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2406 47),Z6426,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3550,(R Z7787 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z687 78),(R Z5407 u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1498 u94 94),(R Z5853 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6628,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4792,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R Z5551 u109 109),Z932,Z932⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6118,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7080 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5195 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),(R (R Z5645 u32 32) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6296,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,(R Z7568 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z535,(R (R Z5327 u32 32) u96 96),Z535,Z535⟩,⟨Z1338,(R Z5791 u109 109),Z1338,Z1338⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6478 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3641⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5433 u32 32) u96 96),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R Z1600 u96 96),(R Z5869 u117 117),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2821 u117 117),Z6713,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z4834 u32 32) u96 96) u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z998 84),(R Z5585 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1974,(R Z6162 u116 116),Z1974,Z1974⟩,⟨(R u121 Z3047 121),(R Z7165 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5232,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z5734 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2187,(R Z6334 u108 108),Z2187,Z2187⟩,⟨Z3424,(R Z7674 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z561,(R Z5365 u109 109),Z561,Z561⟩,⟨Z1377,(R Z5810 u127 127),Z1377,Z1377⟩,⟨(R u121 Z2535 121),(R Z6518 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5470,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u65 Z1704 65),Z5982,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6779,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4451 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5500,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z6032,Z1758,Z1758⟩,⟨(R Z2925 u116 116),Z6890,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4869,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1046,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1046,Z1046⟩,⟨Z2054,Z6212,Z2054,Z2054⟩,⟨(R u126 Z3201 126),(R Z7261 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z5276 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1215 84),(R Z5760 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2268 u36 36),(R Z6396 u116 116),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3500,(R (R Z7755 u28 28) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z621 u14 14),(R Z5392 u109 109),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u30 Z1449 30),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2635,Z6584,Z2635,Z2635⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4721,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R (R Z5519 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z6082,Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z7023 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4890 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1084 30),(R (R Z5633 u32 32) u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 Z2074 100),(R Z6256 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3322,(R Z7475 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z514,(R Z5306 u127 127),Z514,Z514⟩,⟨(R u121 Z1277 121),(R Z5779 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2413 47),(R Z6434 u108 108),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3569,(R Z7804 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5411 u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5857 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2732,(R Z6666 u116 116),Z2732,Z2732⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4797,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z941 u20 20),(R Z5560 u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,Z6126,Z1931,Z1931⟩,⟨Z3018,Z7113,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z5205,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1129,Z1129⟩,⟨Z2136,Z6304,Z2136,Z2136⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z543 u67 67),Z5338,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1352,(R (R Z5795 u109 109) u127 127),Z1352,Z1352⟩,⟨(R (R Z2502 u108 108) u111 111),Z6490,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3675⟩,⟨⟨(R u71 Z733 71),(R (R Z5437 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5956,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2828,Z6739,Z2828,Z2828⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4849,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5601 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1981 7),Z6172,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),(R Z7192 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5238 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5741,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u35 35),Z6346,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3430,(R Z7696 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z574,(R Z5372 u127 127),Z574,Z574⟩,⟨Z1390,(R Z5816 u127 127),Z1390,Z1390⟩,⟨(R u121 Z2548 121),Z6532,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨Z791,Z5475,Z791,Z791⟩,⟨(R Z1735 u36 36),(R Z5990 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6789 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4461 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z5506,Z859,Z859⟩,⟨(R u100 (R u99 Z1794 99) 100),Z6046,(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨(R Z2929 u116 116),Z6895,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4873,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1060,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1060,Z1060⟩,⟨Z2058,(R Z6220 u108 108),Z2058,Z2058⟩,⟨(R u126 Z3207 126),(R Z7292 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z479 78),Z5282,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1227 84),(R Z5765 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2386 126),Z6404,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,(R Z7762 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z5396 u109 109) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1461,Z5840,Z1461,Z1461⟩,⟨(R u99 Z2656 99),(R Z6596 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4776 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R Z5538 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1888,Z6100,Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z7044,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4895,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1105,Z1105⟩,⟨Z2083,Z6272,Z2083,Z2083⟩,⟨Z3335,(R Z7491 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z520,Z5310,Z520,Z520⟩,⟨Z1288,(R Z5783 u117 117),Z1288,Z1288⟩,⟨(R u47 Z2425 47),Z6448,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3609,(R (R Z7838 u108 108) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5415,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1571,(R Z5861 u127 127),Z1571,Z1571⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6682 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4825 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),Z5567,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1951,Z6134,Z1951,Z1951⟩,⟨(R u57 Z3022 57),(R (R Z7133 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5214 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5708,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6312 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z547,(R (R (R Z5344 u32 32) u96 96) u109 109),Z547,Z547⟩,⟨(R Z1364 u28 28),Z5800,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2506 u108 108),Z6498,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3691⟩,⟨⟨(R u71 Z745 71),(R (R Z5441 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5964,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2837,Z6749,Z2837,Z2837⟩,Z3868⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4855 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1013 84),(R (R Z5605 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1993 7),Z6180,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7200 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5242 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5746 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,Z6356,Z2243,Z2243⟩,⟨Z3446,(R (R Z7728 u108 108) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z580,Z5377,Z580,Z580⟩,⟨(R u84 Z1422 84),(R Z5821 u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6548 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3739⟩,⟨⟨Z802,(R Z5480 u127 127),Z802,Z802⟩,⟨(R u100 Z1740 100),Z5998,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2888,(R Z6808 u28 28),Z2888,Z2888⟩,(R (R Z4319 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4567,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z886 u20 20),(R (R Z5511 u32 32) u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u99 Z1805 99),Z6054,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4877 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5625 u32 32) u96 96) u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2064,Z6232,Z2064,Z2064⟩,⟨(R u126 Z3301 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u78 Z483 78),(R Z5289 u109 109),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u57 Z1242 57),Z5769,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6412 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3522,(R Z7772 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z679 78),(R Z5402 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1490,(R Z5846 u127 127),Z1490,Z1490⟩,⟨Z2667,Z6610,Z2667,Z2667⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4783 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z909,(R Z5547 u117 117),Z909,Z909⟩,⟨(R (R Z1919 u69 69) u109 109),Z6110,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u121 Z2961 121),Z7063,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4899 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R (R Z5641 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R Z6286 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,(R Z7530 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z526,Z5321,Z526,Z526⟩,⟨Z1316,(R Z5787 u127 127),Z1316,Z1316⟩,⟨(R u47 Z2459 47),(R Z6456 u28 28),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3632,(R (R Z7851 u108 108) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z713 7),(R Z5423 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1578 u32 32),(R (R Z5865 u117 117) u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2813 126),(R Z6698 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3837⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4830 u32 32) u96 96) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),Z5575,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1963,Z6148,Z1963,Z1963⟩,⟨(R u57 Z3032 57),(R Z7150 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R (R Z5222 u32 32) u96 96),Z387,Z387⟩,⟨(R u7 Z1146 7),Z5718,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6326,Z2171,Z2171⟩,⟨Z3388,Z7637,Z3388,Z3388⟩⟩,⟨⟨Z553,(R (R (R Z5348 u32 32) u96 96) u117 117),Z553,Z553⟩,⟨Z1372,Z5804,Z1372,Z1372⟩,⟨(R u57 Z2518 57),Z6510,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩,⟨⟨Z765,(R Z5460 u117 117),Z765,Z765⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5974,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2851,Z6759,Z2851,Z2851⟩,Z3882⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4861,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5609 u32 32) u96 96) u109 109),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2013 71),Z6188,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3120 u108 108),(R Z7217 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z450,(R (R (R Z5246 u32 32) u96 96) u127 127),Z450,Z450⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5752 u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2249,(R Z6364 u28 28),Z2249,Z2249⟩,⟨Z3471,(R (R Z7737 u28 28) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z594 u108 108),(R Z5382 u109 109),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1429 84),(R Z5825 u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2607 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3756⟩,⟨⟨(R u1 Z817 1),Z5488,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1749 100),Z6012,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6879 u108 108) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4427 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4443 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5497,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1754 100),Z6026,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2914,Z6887,Z2914,Z2914⟩⟩,⟨⟨(R u78 Z293 78),Z4866,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1032,(R (R Z5614 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2044,Z6198,Z2044,Z2044⟩,⟨(R u126 Z3197 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z469,Z5270,Z469,Z469⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5757 u117 117),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2261,Z6382,Z2261,Z2261⟩,⟨Z3491,(R (R Z7746 u28 28) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z599,(R Z5389 u127 127),Z599,Z599⟩,⟨(R Z1443 u96 96),(R (R Z5831 u109 109) u127 127),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2613,Z6572,Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4691 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z895,(R (R Z5516 u32 32) u96 96),Z895,Z895⟩,⟨(R u100 (R u99 Z1851 99) 100),(R Z6064 u28 28),(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,⟨(R u121 Z2950 121),(R Z6996 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4887,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1079,Z1079⟩,⟨Z2071,Z6250,Z2071,Z2071⟩,⟨Z3318,(R Z7452 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z493,(R Z5303 u117 117),Z493,Z493⟩,⟨(R u121 Z1271 121),Z5776,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2407 47),Z6428,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3551,(R (R Z7792 u108 108) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u78 Z689 78),(R Z5408 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1499,Z5854,Z1499,Z1499⟩,⟨(R (R Z2690 u20 20) u36 36),Z6656,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z5553,Z935,Z935⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7090,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z5198,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5646 u32 32) u96 96) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z6298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,(R Z7578 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z538,Z5334,Z538,Z538⟩,⟨(R Z1339 u94 94),(R (R Z5792 u109 109) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2495,(R Z6480 u108 108),Z2495,Z2495⟩,Z3663⟩,⟨⟨(R u7 Z722 7),(R (R Z5434 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5871 u117 117) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2825,Z6731,Z2825,Z2825⟩,Z3859⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4835 u32 32) u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z999 84),(R (R Z5598 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1975,(R Z6164 u116 116),Z1975,Z1975⟩,⟨(R u121 Z3048 121),Z7166,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5234 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5736,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u108 108),(R Z6336 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3425,(R (R Z7683 u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z564,Z5368,Z564,Z564⟩,⟨Z1384,(R Z5812 u117 117),Z1384,Z1384⟩,⟨(R u121 Z2541 121),(R Z6526 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3718⟩,⟨⟨(R Z783 u32 32),Z5471,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1712,Z5984,Z1712,Z1712⟩,⟨(R Z2874 u117 117),(R Z6783 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5502 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z6036,Z1763,Z1763⟩,⟨(R Z2926 u116 116),(R Z6891 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4870,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,(R (R Z5618 u32 32) u96 96),Z1049,Z1049⟩,⟨(R Z2055 u36 36),Z6214,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z3202 126),(R Z7279 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z476,(R Z5277 u109 109),Z476,Z476⟩,⟨(R u84 Z1220 84),(R Z5761 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u47 Z2306 47),Z6398,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3501,(R (R Z7757 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z5393 u109 109) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u30 Z1450 30),(R Z5835 u109 109),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2637 u35 35),(R Z6586 u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4771 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,Z6084,Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4891,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u30 Z1087 30),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2075 100),Z6260,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3324,(R Z7481 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z515,(R Z5307 u117 117),Z515,Z515⟩,⟨(R u121 Z1279 121),Z5780,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2415 47),(R Z6442 u116 116),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3572,(R (R Z7813 u108 108) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5412 u117 117),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1553,(R Z5858 u117 117),Z1553,Z1553⟩,⟨Z2735,(R Z6668 u116 116),Z2735,Z2735⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4800 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R (R Z5562 u109 109) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1937,Z6128,Z1937,Z1937⟩,⟨(R u57 Z3019 57),Z7123,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5207 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R (R Z5650 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2138,Z6306,Z2138,Z2138⟩,⟨Z3376,(R Z7592 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z5341 u32 32) u96 96),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1355,Z5796,Z1355,Z1355⟩,⟨(R (R Z2503 u108 108) u111 111),Z6492,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3677⟩,⟨⟨(R u71 Z736 71),(R (R Z5438 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1605 u127 127),Z5958,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2829,Z6743,Z2829,Z2829⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4852,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5602 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6174,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨Z3071,Z7193,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R Z5743 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2230 99),Z6348,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3437,(R Z7701 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z575,Z5373,Z575,Z575⟩,⟨Z1391,(R Z5817 u109 109),Z1391,Z1391⟩,⟨Z2560,(R Z6534 u28 28),Z2560,Z2560⟩,Z3735⟩,⟨⟨(R u78 Z795 78),Z5476,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1736 u36 36),(R Z5992 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2878,(R Z6791 u116 116),Z2878,Z2878⟩,(R (R Z4261 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4463 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R Z5507 u127 127),Z864,Z864⟩,⟨(R u100 (R u99 Z1796 99) 100),Z6048,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨(R Z2930 u116 116),Z6896,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4874,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1070 u69 69),(R (R Z5622 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2059,(R Z6226 u116 116),Z2059,Z2059⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7322 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z480,Z5283,Z480,Z480⟩,⟨(R Z1232 u96 96),(R Z5766 u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u126 Z2388 126),Z6406,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z631 78),Z5397,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1484,Z5841,Z1484,Z1484⟩,⟨(R u99 Z2658 99),Z6598,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4777,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z5544,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,Z6102,Z1893,Z1893⟩,⟨(R u121 Z2958 121),Z7048,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4896,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1106,(R (R Z5638 u32 32) u96 96),Z1106,Z1106⟩,⟨(R u57 Z2086 57),Z6276,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,(R Z7522 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z522,(R Z5311 u127 127),Z522,Z522⟩,⟨(R u30 Z1293 30),(R Z5784 u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u47 Z2426 47),Z6450,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3610,(R Z7839 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z705,(R Z5416 u127 127),Z705,Z705⟩,⟨Z1572,(R Z5862 u127 127),Z1572,Z1572⟩,⟨(R (R Z2744 u54 54) u61 61),Z6686,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4827 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z5568 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1954,Z6136,Z1954,Z1954⟩,⟨(R u57 Z3029 57),Z7140,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z369 71),Z5219,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5710,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6314,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3384,(R Z7601 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z548,(R (R Z5345 u32 32) u96 96),Z548,Z548⟩,⟨(R Z1365 u28 28),(R Z5801 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,Z6500,Z2507,Z2507⟩,Z3694⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5968,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2838,Z6750,Z2838,Z2838⟩,Z3875⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4856,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1017 84),(R (R Z5606 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6182,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7201,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z5243 u32 32) u96 96) u117 117),Z436,Z436⟩,⟨Z1177,(R (R Z5749 u117 117) u127 127),Z1177,Z1177⟩,⟨Z2245,Z6358,Z2245,Z2245⟩,⟨Z3447,(R Z7729 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z584,Z5379,Z584,Z584⟩,⟨Z1423,(R (R Z5822 u109 109) u127 127),Z1423,Z1423⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6550 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3752⟩,⟨⟨(R Z809 u96 96),(R Z5481 u109 109),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1741 100),Z6006,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2897,(R Z6843 u28 28),Z2897,Z2897⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4633 u109 109) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R (R Z5512 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1808 99),Z6056,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u57 Z2946 57),(R Z6913 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4882 u109 109) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5626 u32 32) u96 96) u109 109),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z2067 100),Z6236,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3302 126),(R Z7407 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z484 78),(R Z5290 u109 109),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u57 Z1248 57),Z5771,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6414,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3545,Z7775,Z3545,Z3545⟩⟩,⟨⟨(R u78 Z680 78),Z5403,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1495 u94 94),Z5850,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2668,(R Z6614 u108 108),Z2668,Z2668⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4786 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z910,Z5548,Z910,Z910⟩,⟨(R (R Z1920 u69 69) u117 117),Z6112,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2962 121),(R Z7072 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4901,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R Z6288 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3352,(R Z7535 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z529,Z5322,Z529,Z529⟩,⟨Z1328,(R Z5788 u127 127),Z1328,Z1328⟩,⟨(R u47 Z2461 47),Z6460,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3633⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5427 u117 117),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1579,Z5866,Z1579,Z1579⟩,⟨(R u126 Z2815 126),(R Z6700 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3839⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4831 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z961,Z5578,Z961,Z961⟩,⟨Z1966,Z6150,Z1966,Z1966⟩,⟨(R u57 Z3033 57),Z7158,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),Z5226,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5721 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u108 108),Z6328,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3390,(R Z7656 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z555,(R (R Z5349 u32 32) u96 96),Z555,Z555⟩,⟨Z1373,Z5805,Z1373,Z1373⟩,⟨(R u57 Z2521 57),Z6512,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3710⟩,⟨⟨Z776,(R Z5463 u127 127),Z776,Z776⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5976,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2857,(R Z6760 u108 108),Z2857,Z2857⟩,Z3883⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4862,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5610 u32 32) u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6190,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7223 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z454,(R Z5260 u109 109),Z454,Z454⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5753 u109 109),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2252,Z6368,Z2252,Z2252⟩,⟨Z3472,(R (R Z7739 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z595 u108 108),Z5383,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1434 84),(R Z5826 u109 109),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2608 u116 116),(R (R Z6564 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3757⟩,⟨⟨(R u1 Z823 1),Z5489,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1750 100),(R Z6014 u108 108),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6880 u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4429 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4447 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5498 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z6028,Z1755,Z1755⟩,⟨Z2920,Z6888,Z2920,Z2920⟩⟩,⟨⟨(R Z296 u69 69),(R Z4867 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1038,(R (R Z5615 u32 32) u96 96),Z1038,Z1038⟩,⟨(R Z2052 u36 36),Z6200,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3198 126),(R (R Z7255 u28 28) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z470,Z5274,Z470,Z470⟩,⟨(R u84 Z1209 84),Z5758,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2266 u36 36),(R Z6386 u108 108),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3495,(R Z7747 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z615,(R Z5390 u109 109),Z615,Z615⟩,⟨Z1447,(R (R Z5832 u109 109) u117 117),Z1447,Z1447⟩,⟨Z2620,Z6580,Z2620,Z2620⟩,Z3778⟩⟩,⟨⟨⟨Z35,(R Z4709 u117 117),Z35,Z35⟩,⟨Z897,(R (R (R Z5517 u32 32) u96 96) u117 117),Z897,Z897⟩,⟨(R u100 Z1857 100),Z6068,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2951 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4888 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1081 30),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2072,Z6252,Z2072,Z2072⟩,⟨Z3319,Z7456,Z3319,Z3319⟩⟩,⟨⟨Z499,Z5304,Z499,Z499⟩,⟨(R u121 Z1274 121),Z5777,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2409 47),Z6430,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3563,(R Z7793 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z693 78),Z5409,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5855,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6658 u108 108),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R Z5558 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z6122,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z5199,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5647 u32 32) u96 96) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z6300,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,(R Z7588 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z540 u67 67),Z5335,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1340 u94 94),(R Z5793 u109 109),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2500,(R Z6486 u116 116),Z2500,Z2500⟩,Z3666⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5872 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2826,Z6733,Z2826,Z2826⟩,Z3860⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4836 u32 32) u96 96),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1001 84),(R (R Z5599 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1976,Z6166,Z1976,Z1976⟩,⟨(R u121 Z3058 121),(R Z7169 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5236 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z5738,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R Z6342 u116 116),Z2189,Z2189⟩,⟨Z3427,(R Z7692 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z570 u28 28),Z5370,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1388,Z5814,Z1388,Z1388⟩,⟨(R u121 Z2542 121),(R Z6528 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩,⟨⟨(R u78 Z785 78),(R Z5472 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1729,Z5986,Z1729,Z1729⟩,⟨(R (R Z2875 u117 117) u127 127),Z6784,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5503 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 (R u99 Z1792 99) 100),Z6040,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨(R Z2927 u116 116),Z6892,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4871,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R (R Z5619 u32 32) u96 96),Z1051,Z1051⟩,⟨(R Z2056 u36 36),Z6216,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z3204 126),(R (R Z7288 u108 108) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z477 78),Z5278,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1221 84),(R Z5762 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u47 Z2310 47),Z6400,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3503,(R (R Z7759 u28 28) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z625,(R Z5394 u109 109),Z625,Z625⟩,⟨(R u30 Z1455 30),(R (R Z5836 u109 109) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u99 Z2651 99),(R Z6588 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z5534 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1883,(R Z6086 u108 108),Z1883,Z1883⟩,⟨(R u121 Z2955 121),Z7038,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,Z4892,Z334,Z334⟩,⟨Z1088,(R (R Z5635 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2076,Z6262,Z2076,Z2076⟩,⟨Z3325,(R (R Z7484 u108 108) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z518,(R Z5308 u117 117),Z518,Z518⟩,⟨(R u121 Z1280 121),Z5781,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2417 47),(R Z6444 u116 116),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3574,(R Z7814 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5413 u117 117),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1565,(R (R Z5859 u117 117) u127 127),Z1565,Z1565⟩,⟨(R (R Z2740 u54 54) u61 61),Z6672,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4807,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R (R Z5565 u109 109) u127 127),Z943,Z943⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6130 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z7128 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5209 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,Z6308,Z2140,Z2140⟩,⟨Z3378,(R (R Z7593 u28 28) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z5342 u32 32) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1358,Z5797,Z1358,Z1358⟩,⟨(R Z2504 u111 111),(R Z6494 u28 28),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3689⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z5960,Z1659,Z1659⟩,⟨Z2830,(R Z6744 u108 108),Z2830,Z2830⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4853,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5603 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),Z6176,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7197,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5240 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5744,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2235 99),Z6350,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3441,(R Z7719 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z577,Z5375,Z577,Z577⟩,⟨Z1392,(R Z5818 u109 109),Z1392,Z1392⟩,⟨Z2563,(R Z6536 u28 28),Z2563,Z2563⟩,Z3737⟩,⟨⟨(R u78 Z797 78),Z5478,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1738 u36 36),Z5994,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2884,Z6792,Z2884,Z2884⟩,(R (R Z4263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5508 u127 127),Z882,Z882⟩,⟨(R u100 (R u99 Z1797 99) 100),Z6050,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨(R u57 Z2939 57),(R Z6897 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4875 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5623 u32 32) u96 96),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u100 Z2061 100),(R Z6228 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u47 Z3231 47),(R Z7354 u28 28),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z481,(R Z5284 u127 127),Z481,Z481⟩,⟨Z1235,(R (R Z5767 u109 109) u127 127),Z1235,Z1235⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6408,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3519,(R (R Z7765 u28 28) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z637,Z5398,Z637,Z637⟩,⟨Z1485,(R Z5842 u127 127),Z1485,Z1485⟩,⟨(R u99 Z2659 99),Z6600,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4780 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,Z5545,Z907,Z907⟩,⟨Z1895,Z6104,Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R Z7049 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4897 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z6278 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,(R Z7526 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z523,(R Z5312 u127 127),Z523,Z523⟩,⟨(R u30 Z1305 30),(R (R Z5785 u117 117) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u47 Z2427 47),Z6452,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3611,(R (R Z7844 u108 108) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z707 7),(R Z5417 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),(R Z5863 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2809 126),Z6688,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4828 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z5571 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,⟨(R u57 Z3030 57),(R Z7141 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),Z5220,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5715,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6316,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3385,(R Z7619 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z550,(R (R Z5346 u32 32) u96 96),Z550,Z550⟩,⟨Z1369,Z5802,Z1369,Z1369⟩,⟨(R u57 Z2509 57),Z6502,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩,⟨⟨(R Z754 u111 111),(R Z5456 u109 109),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1694 65),Z5970,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2848,(R Z6754 u28 28),Z2848,Z2848⟩,Z3880⟩⟩,⟨⟨⟨Z270,Z4857,Z270,Z270⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5607 u32 32) u96 96) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2007 71),Z6184,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3104,(R Z7205 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z440,(R (R Z5244 u32 32) u96 96),Z440,Z440⟩,⟨Z1182,Z5750,Z1182,Z1182⟩,⟨Z2246,Z6360,Z2246,Z2246⟩,⟨Z3469,(R Z7733 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z589,Z5380,Z589,Z589⟩,⟨Z1424,(R Z5823 u109 109),Z1424,Z1424⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6552 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3754⟩,⟨⟨Z811,(R Z5483 u109 109),Z811,Z811⟩,⟨Z1743,Z6008,Z1743,Z1743⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6844 u28 28) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6058,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z2947 57),(R Z6961 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4883,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1076,Z1076⟩,⟨(R u100 Z2068 100),Z6240,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z3304 126),(R Z7413 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z5291 u109 109) u127 127),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1265 121),Z5772,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u47 Z2402 47),Z6416,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3546,(R Z7783 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z683 78),Z5405,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1496 u94 94),(R Z5851 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2671,(R Z6622 u116 116),Z2671,Z2671⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z915,Z5549,Z915,Z915⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6114,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z7077,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4902 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z6292,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3353,(R Z7553 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z531,Z5324,Z531,Z531⟩,⟨(R Z1336 u94 94),(R Z5789 u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u47 Z2463 47),Z6472,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3635⟩,⟨⟨(R u7 Z716 7),(R Z5430 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R Z5867 u127 127),Z1590,Z1590⟩,⟨(R u126 Z2816 126),(R Z6710 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4832 u32 32) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z969 u67 67),(R Z5580 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1971,Z6152,Z1971,Z1971⟩,⟨(R u57 Z3034 57),(R Z7159 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5227 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5723,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u108 108),Z6330,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3413,(R Z7658 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z557,(R (R Z5350 u32 32) u96 96),Z557,Z557⟩,⟨Z1375,(R Z5806 u127 127),Z1375,Z1375⟩,⟨(R u57 Z2522 57),Z6514,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3712⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z5467,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5978,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2858,(R Z6762 u116 116),Z2858,Z2858⟩,Z3884⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4863,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5611 u32 32) u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2019 71),Z6192,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7234 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z456,Z5265,Z456,Z456⟩,⟨(R Z1205 u20 20),Z5754,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,⟨Z3475,(R Z7740 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z596 u108 108),Z5384,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1435 84),(R (R Z5827 u109 109) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2610 u116 116),(R Z6566 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3762⟩,⟨⟨(R u1 Z828 1),Z5494,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1751 100),(R Z6016 u108 108),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2908,Z6884,Z2908,Z2908⟩,(R (R Z4431 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4449 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5499 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z6030,Z1756,Z1756⟩,⟨Z2924,Z6889,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z302 7),(R Z4868 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1044,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1044,Z1044⟩,⟨(R Z2053 u36 36),Z6202,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z3200 126),(R Z7256 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z472 78),Z5275,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1212,Z5759,Z1212,Z1212⟩,⟨(R Z2267 u36 36),(R Z6394 u116 116),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3498,(R Z7754 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z620 u14 14),(R Z5391 u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u30 Z1448 30),(R (R Z5833 u109 109) u117 117),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R Z2634 u35 35),Z6582,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4711 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,(R (R Z5518 u32 32) u96 96),Z899,Z899⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6080,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u121 Z2952 121),Z7008,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4889,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R (R Z5632 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u100 Z2073 100),(R Z6254 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3320,(R Z7457 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z503,Z5305,Z503,Z503⟩,⟨(R u121 Z1276 121),(R Z5778 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2411 47),Z6432,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3564,(R Z7796 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z696 78),Z5410,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5856 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6660 u108 108),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4796,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R Z5559 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z6124,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7102,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z5203,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5648 u32 32) u96 96) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2131 u109 109),Z6302,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3373,(R Z7589 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z541 u67 67),Z5337,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1341,(R Z5794 u109 109),Z1341,Z1341⟩,⟨(R (R Z2501 u108 108) u111 111),(R Z6488 u116 116),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3670⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5436 u32 32) u96 96),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5954,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2827,(R Z6738 u28 28),Z2827,Z2827⟩,Z3861⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1002 84),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1977,Z6168,Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z7188,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5237 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z5740,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u47 Z2196 47),(R Z6344 u116 116),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3428,(R (R Z7693 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z573,Z5371,Z573,Z573⟩,⟨Z1389,(R Z5815 u127 127),Z1389,Z1389⟩,⟨(R u121 Z2547 121),Z6530,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3730⟩,⟨⟨(R u78 Z788 78),Z5474,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1734 u36 36),Z5988,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2876 u127 127),Z6788,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4459 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z5505 u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 (R u99 Z1793 99) 100),Z6044,(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨Z2928,Z6893,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z306 7),(R Z4872 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,(R (R Z5620 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u100 Z2057 100),(R Z6218 u108 108),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z3205 126),(R Z7289 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z478 78),Z5280,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1224,(R (R Z5764 u109 109) u117 117),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),Z6402,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3505,(R (R Z7761 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z626 78),(R Z5395 u109 109),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1458,(R (R Z5837 u109 109) u127 127),Z1458,Z1458⟩,⟨(R u99 Z2655 99),(R Z6594 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z5535,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,(R Z6094 u116 116),Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R Z7043 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4893 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R (R Z5636 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2080,Z6264,Z2080,Z2080⟩,⟨Z3326,(R Z7485 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z519,(R (R Z5309 u117 117) u127 127),Z519,Z519⟩,⟨Z1282,(R Z5782 u127 127),Z1282,Z1282⟩,⟨(R u47 Z2423 47),Z6446,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3579,(R Z7833 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5414 u117 117) u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1566,Z5860,Z1566,Z1566⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6674 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3828⟩⟩,⟨⟨⟨Z87,(R (R Z4813 u32 32) u96 96),Z87,Z87⟩,⟨(R u84 Z944 84),Z5566,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6132 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R Z7132 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),Z5213,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R Z6310 u28 28),Z2151,Z2151⟩,⟨Z3380,(R (R Z7595 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z546,(R (R Z5343 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1363 u28 28),Z5799,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2505 u108 108) u111 111),(R Z6496 u28 28),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3690⟩,⟨⟨(R u71 Z742 71),(R (R Z5440 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5962,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2836,(R Z6746 u116 116),Z2836,Z2836⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6178,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7198 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5241 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5745,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6354,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3443,(R Z7723 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z578,Z5376,Z578,Z578⟩,⟨Z1393,(R (R Z5819 u109 109) u117 117),Z1393,Z1393⟩,⟨Z2576,(R Z6538 u28 28),Z2576,Z2576⟩,Z3738⟩,⟨⟨(R u78 Z799 78),Z5479,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1739 100),Z5996,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2885,(R Z6802 u108 108),Z2885,Z2885⟩,(R (R Z4317 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4565,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R (R Z5510 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 (R u99 Z1799 99) 100),Z6052,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨(R u57 Z2940 57),(R Z6899 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4876 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R Z5624 u32 32) u96 96) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2062 100),Z6230,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7357 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z482,(R (R Z5288 u109 109) u117 117),Z482,Z482⟩,⟨(R u57 Z1239 57),Z5768,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2391 126),(R Z6410 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,(R (R Z7768 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5401,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1487,Z5844,Z1487,Z1487⟩,⟨(R Z2661 u116 116),Z6608,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4782,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,Z5546,Z908,Z908⟩,⟨Z1897,Z6108,Z1897,Z1897⟩,⟨(R u121 Z2960 121),(R Z7051 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4898 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,(R (R Z5640 u32 32) u96 96),Z1112,Z1112⟩,⟨(R u57 Z2095 57),(R Z6280 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,(R (R Z7527 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z525,(R (R Z5314 u32 32) u96 96),Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),Z5786,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2454,(R Z6454 u28 28),Z2454,Z2454⟩,⟨Z3613,(R Z7845 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5418 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1577 u32 32),(R Z5864 u117 117),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2812 126),(R (R Z6694 u108 108) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3835⟩⟩,⟨⟨⟨Z141,(R (R Z4829 u32 32) u96 96),Z141,Z141⟩,⟨(R u84 Z950 84),(R Z5573 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1962,Z6146,Z1962,Z1962⟩,⟨(R u57 Z3031 57),Z7147,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z386,(R Z5221 u127 127),Z386,Z386⟩,⟨(R u7 Z1145 7),(R Z5717 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6318,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3386,(R (R Z7628 u108 108) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z551,(R (R Z5347 u32 32) u96 96),Z551,Z551⟩,⟨Z1370,(R Z5803 u117 117),Z1370,Z1370⟩,⟨(R u57 Z2512 57),Z6504,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3707⟩,⟨⟨Z758,Z5459,Z758,Z758⟩,⟨(R u65 Z1695 65),Z5972,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2850,Z6755,Z2850,Z2850⟩,Z3881⟩⟩,⟨⟨⟨(R Z271 u14 14),Z4859,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5608 u32 32) u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6186,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7211 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z443,(R (R Z5245 u32 32) u96 96),Z443,Z443⟩,⟨Z1198,(R Z5751 u127 127),Z1198,Z1198⟩,⟨Z2248,(R Z6362 u28 28),Z2248,Z2248⟩,⟨Z3470,(R Z7736 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z593,(R Z5381 u127 127),Z593,Z593⟩,⟨(R u84 Z1428 84),(R (R Z5824 u109 109) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6554 u28 28) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3755⟩,⟨⟨(R u1 Z814 1),(R (R Z5487 u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z6010,Z1746,Z1746⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6852 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4425 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4667,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),(R (R Z5514 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 (R u99 Z1845 99) 100),Z6060,(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6976,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4884,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1077,Z1077⟩,⟨(R u100 Z2069 100),Z6244,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7448 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z486,Z5296,Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5773 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2404 47),Z6418,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3547,(R Z7785 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z685 78),Z5406,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1497 u94 94),(R Z5852 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2677,Z6626,Z2677,Z2677⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4790,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z5550 u127 127),Z917,Z917⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6116,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2964 121),(R Z7078 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4903 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),(R (R Z5644 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z6294,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R (R Z7562 u108 108) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z532,Z5325,Z532,Z532⟩,⟨(R Z1337 u94 94),(R Z5790 u109 109),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2472,Z6476,Z2472,Z2472⟩,Z3637⟩,⟨⟨(R u7 Z719 7),(R (R Z5432 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5868 u127 127),Z1591,Z1591⟩,⟨(R u126 Z2818 126),(R Z6712 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4833 u32 32) u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z997 84),(R (R Z5583 u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1972,(R Z6154 u108 108),Z1972,Z1972⟩,⟨(R u121 Z3046 121),(R Z7163 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5230,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5731 u109 109) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u108 108),Z6332,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3422,Z7659,Z3422,Z3422⟩⟩,⟨⟨Z559,(R (R (R Z5351 u32 32) u96 96) u127 127),Z559,Z559⟩,⟨Z1376,Z5808,Z1376,Z1376⟩,⟨(R u57 Z2524 57),Z6516,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3713⟩,⟨⟨(R Z780 u14 14),(R Z5469 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1703 65),Z5980,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6763,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z4864 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1023,(R (R Z5612 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6194 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7244 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),Z5266,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1206 u32 32),Z5755,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2255,Z6378,Z2255,Z2255⟩,⟨Z3488,(R Z7742 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z597 u108 108),Z5385,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1436,(R (R Z5828 u109 109) u117 117),Z1436,Z1436⟩,⟨Z2611,(R Z6568 u28 28),Z2611,Z2611⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R Z5495 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1752 100),(R Z6022 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2912,Z6885,Z2912,Z2912⟩,(R (R Z4433 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38271 ok38271)
