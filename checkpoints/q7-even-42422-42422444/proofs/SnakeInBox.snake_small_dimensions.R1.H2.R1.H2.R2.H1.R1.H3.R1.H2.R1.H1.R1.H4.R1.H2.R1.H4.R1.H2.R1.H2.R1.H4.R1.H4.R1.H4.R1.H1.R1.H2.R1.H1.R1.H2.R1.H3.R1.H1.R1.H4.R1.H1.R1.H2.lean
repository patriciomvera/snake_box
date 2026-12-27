import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s27715 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126450951569415) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 1116994974384062522) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436465227) (lf 1130507970409906202) (lf 5436465227) (lf 5436465227)) (lf 3178761)) (node (node (lf 1138699) (lf 131956428996720) (lf 1138699) (lf 1138699)) (node (lf 1351104630041640972) (lf 102261695512634) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9076798002144061571270) (lf 1130534361910591562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227975)) (node (node (lf 10403094675) (lf 9150611973642008690728) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 117661972922454) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13208400242012121219142) (lf 8781415867995595816972) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 12215091211)) (node (node (lf 4228112411) (lf 1080958477025542188) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 9150666050922397696102) (lf 15235375299) (lf 15235375299)) (node (lf 16175177905) (lf 7969885257028256448574) (lf 16175177905) (lf 16175177905)) (lf 12214919274))) (node (node (node (lf 1335431) (lf 1026915283510263852) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 125356540198984) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714443) (lf 1130534359360454692) (lf 16040714443) (lf 16040714443)) (lf 3227925)) (node (node (lf 112711552835717) (lf 774711503340535848) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 1116994970625966138) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 7674539163777948139528) (lf 16711885013) (lf 16711885013)) (lf 3490139)) (node (node (lf 14295474325) (lf 810742498040643628) (lf 14295474325) (lf 14295474325)) (node (lf 8120705065) (lf 1117010369560117334) (lf 8120705065) (lf 8120705065)) (node (lf 16175112361) (lf 7305766419586253045782) (lf 16175112361) (lf 16175112361)) (lf 810740301231980584)) (node (node (lf 1581215) (lf 7896071253637961613364) (lf 1581215) (lf 1581215)) (node (lf 56630687899719) (lf 1130512367248523272) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056403) (lf 8781623065464292442182) (lf 2056403) (lf 2056403)) (lf 116561118584896))) (node (node (node (lf 4630618117) (lf 125356540657764) (lf 4630618117) (lf 4630618117)) (node (lf 11342766245) (lf 14228570218) (lf 11342766245) (lf 11342766245)) (node (lf 132505178579089) (lf 1130517867088445482) (lf 132505178579089) (lf 132505178579089)) (lf 3244331)) (node (node (lf 1187979) (lf 1026920781873709096) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 116561118478400) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1008928926440472734) (lf 8781442887394336833544) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375473)) (node (node (lf 12282224791) (lf 1008911881190506540) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 1117024663211278448) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676941) (lf 7969741127546529169444) (lf 15906676941) (lf 15906676941)) (lf 864785695783780396)) (node (node (lf 11208532131) (lf 116560313008180) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 1130517865075179532) (lf 44535120453641) (lf 44535120453641)) (lf 7986798679) (lf 126452897726536))) (node (node (node (lf 319495) (lf 117661435658326) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 15033876606) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9002984002601856041108) (lf 1130522266477199422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227961)) (node (node (lf 5436219409) (lf 9150449844055423057960) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564830864) (lf 105561572851776) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15369789635) (lf 8191327221019652587528) (lf 15369789635) (lf 15369789635)) (lf 3539321)) (node (node (lf 1269787) (lf 963864885371519020) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 1117018066946818148) (lf 4362592305) (lf 4362592305)) (node (lf 131957436235982) (lf 7969885243834116915238) (lf 131957436235982) (lf 131957436235982)) (lf 123157383045172)) (node (node (lf 95119098552483) (lf 9150611980239078457396) (lf 95119098552483) (lf 95119098552483)) (node (lf 113263322349706) (lf 1130493676490096662) (lf 113263322349706) (lf 113263322349706)) (lf 1720444884563640414) (lf 1035945568885194763)))) (node (node (node (node (lf 155659) (lf 126452897923174) (lf 155659) (lf 155659)) (node (lf 8412526040113757855876) (lf 116561118937152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5302214727) (lf 1130517866014703642) (lf 5302214727) (lf 5302214727)) (lf 3326217)) (node (node (lf 614411) (lf 126454307045478) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 112162669314106) (lf 130304007577771) (lf 130304007577771)) (node (lf 9076798002144061472918) (lf 1130534362850115672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3457353)) (node (node (lf 12013756563) (lf 1080956277062713384) (lf 12013756563) (lf 12013756563)) (node (lf 134152566636692) (lf 14228750462) (lf 134152566636692) (lf 134152566636692)) (node (lf 16040911047) (lf 7674737324360576057356) (lf 16040911047) (lf 16040911047)) (lf 15033663495)) (node (node (lf 6375858207) (lf 112162401321012) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 131949851967594) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 7969930293024530235454) (lf 974947) (lf 974947)) (lf 136351656763512))) (node (node (node (lf 1597579) (lf 116560313417780) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 12214845512) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 1130511269750145062) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3277079)) (node (node (lf 7527046280383705464964) (lf 954862088323760168) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1035933474257174592) (lf 4228243495) (lf 4228243495)) (node (lf 778315) (lf 7305649318299359805448) (lf 778315) (lf 778315)) (lf 3391845)) (node (node (lf 99516339626117) (lf 100067101442092) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 15034122346) (lf 1531963) (lf 1531963)) (node (lf 131956832239784) (lf 7674728322658879438870) (lf 131956832239784) (lf 131956832239784)) (lf 92368037019688)) (node (node (lf 1843357) (lf 864790091615698996) (lf 1843357) (lf 1843357)) (node (lf 98531217821735768226848774) (lf 1130522262853320712) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1728691) (lf 123158187737095))) (node (node (node (lf 11074084997) (lf 136351656935544) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 123159665098838) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080987069898670224) (lf 1130507971886301232) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3391789)) (node (node (lf 1302667) (lf 837761894499958824) (lf 1302667) (lf 1302667)) (node (lf 106114751766697) (lf 963875880487796800) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609909481630) (lf 7969849198544423469064) (lf 122609909481630) (lf 122609909481630)) (lf 3482023)) (node (node (lf 7896026205551422750854) (lf 963864884029227052) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705567) (lf 1035951073959657558) (lf 69823216705567) (lf 69823216705567)) (node (lf 1957999) (lf 7674737337554715590692) (lf 1957999) (lf 1957999)) (lf 1080958477897957420)) (node (node (lf 15235080355) (lf 1008923976355463220) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1130534357749841932) (lf 48933166948361) (lf 48933166948361)) (lf 16577781975) (lf 14228750475))) (node (node (node (lf 1368199) (lf 136353133330552) (lf 1368199) (lf 1368199)) (node (lf 102266125508770) (lf 126456051875942) (lf 102266125508770) (lf 102266125508770)) (node (lf 52232775721031) (lf 1130514570298343492) (lf 52232775721031) (lf 52232775721031)) (lf 3522875)) (node (node (lf 14026940557) (lf 963886879764824104) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 15034122312) (lf 12282405043) (lf 12282405043)) (node (lf 1876069) (lf 6272586616372495335436) (lf 1876069) (lf 1876069)) (lf 3359103)) (node (node (lf 102814874558611) (lf 1117015864433901612) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 126458870612070) (lf 1597507) (lf 1597507)) (node (lf 16040902862) (lf 8781623047872106397734) (lf 16040902862) (lf 16040902862)) (lf 102266795671559)) (node (node (lf 125906229436579) (lf 98964503085108) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713566560397) (lf 1130507970141470742) (lf 112713566560397) (lf 112713566560397)) (lf 3187075) (lf 126458870685798)))) (node (node (node (node (lf 548899) (lf 100066833694760) (lf 548899) (lf 548899)) (node (lf 10847144907794660253702) (lf 1035933479626129472) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449731143) (lf 1130494776941264932) (lf 7449731143) (lf 7449731143)) (lf 3293453)) (node (node (lf 1663115) (lf 774711499716657192) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 8855473085556978401338) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709622509781) (lf 7969624018563054534664) (lf 123709622509781) (lf 123709622509781)) (lf 3178833)) (node (node (lf 1243022085866012676) (lf 1080956278002286632) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1107989974220161190) (lf 15034056810) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076870067985174806694) (lf 7969885233938512265236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10470121578)) (node (node (lf 1826975) (lf 1026920782679015476) (lf 1826975) (lf 1826975)) (node (lf 117111747289221) (lf 1130484879457419272) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056437) (lf 7674737355146901635140) (lf 2056437) (lf 2056437)) (lf 963872580610506763))) (node (node (node (lf 7158066364012550996100) (lf 1116991674104348724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 126457528893542) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513254010252492816) (lf 1130522264866586662) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3178789)) (node (node (lf 385041) (lf 810740299017388072) (lf 385041) (lf 385041)) (node (lf 62125695688749) (lf 1117004870659801152) (lf 62125695688749) (lf 62125695688749)) (node (lf 1558297153620230170) (lf 6494001586253917896712) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3424615)) (node (node (lf 7822230220957683957892) (lf 100067101720620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814563866) (lf 1117018066141511780) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61030076604459) (lf 8781650060673777647638) (lf 61030076604459) (lf 61030076604459)) (lf 123156577738792)) (node (node (lf 1843345) (lf 116561924227124) (lf 1843345) (lf 1843345)) (node (lf 963883583311200390) (lf 1130488178260787212) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007253) (lf 1026926277485690944))) (node (node (node (lf 13221601413) (lf 112163072213056) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 1080981570527821910) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430150867) (lf 1130517867491098672) (lf 14430150867) (lf 14430150867)) (lf 3211569)) (node (node (lf 1695903) (lf 837761898123837480) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 123158188081216) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272273) (lf 7969876220142187741192) (lf 15101272273) (lf 15101272273)) (lf 3473779)) (node (node (lf 1237129) (lf 123158993928236) (lf 1237129) (lf 1237129)) (node (lf 106115691405495) (lf 123159664640086) (lf 106115691405495) (lf 106115691405495)) (node (lf 69826572574799) (lf 7305703377987562766374) (lf 69826572574799) (lf 69826572574799)) (lf 94567329153068)) (node (node (lf 1351717) (lf 963869284760207412) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 1130496974890811412) (lf 7181295691) (lf 7181295691)) (lf 8121147481) (lf 136353133191288))) (node (node (node (lf 9740061023700435124228) (lf 131955623690352) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102266058326154) (lf 136351656640618) (lf 102266058326154) (lf 102266058326154)) (node (lf 52232641470487) (lf 1130534361507938372) (lf 52232641470487) (lf 52232641470487)) (lf 3350935)) (node (node (lf 1450129) (lf 1117009267095699496) (lf 1450129) (lf 1450129)) (node (lf 12550856883) (lf 14228111432) (lf 12550856883) (lf 12550856883)) (node (lf 1603336999258325028) (lf 8781343810401557757964) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473791)) (node (node (lf 837756402512576650) (lf 1035922479409578028) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13356277955) (lf 131956428750960) (lf 13356277955) (lf 13356277955)) (node (lf 202317723713584) (lf 7969849220534656024624) (lf 202317723713584) (lf 202317723713584)) (lf 105565331218496)) (node (node (lf 99517145063557) (lf 102266795786298) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323533) (lf 1130517865746268182) (lf 130306155323533) (lf 130306155323533)) (lf 3252619) (lf 131956428636171)))) (node (node (node (node (lf 1204357) (lf 94568469561388) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 13691699272) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966989007) (lf 1130512369127571492) (lf 14966989007) (lf 14966989007)) (lf 3260687)) (node (node (lf 9887652990688889487364) (lf 8486276985408123666472) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693858444) (lf 1116994970223198266) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272279) (lf 7674521149379438624776) (lf 15101272279) (lf 15101272279)) (lf 3342673)) (node (node (lf 99516339626131) (lf 954862088592195628) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 1117018065604640868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16712081639) (lf 7969741119849947774998) (lf 16712081639) (lf 16712081639)) (lf 10470121598)) (node (node (lf 12819095703) (lf 9150422829054728552500) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 1130494775062216712) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023651) (lf 7969903275824812474438) (lf 2023651) (lf 2023651)) (lf 102261695397899))) (node (node (node (lf 2483101701) (lf 13691699356) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 117661972742230) (lf 2751766537) (lf 2751766537)) (node (lf 123709085573325) (lf 1130507971483648042) (lf 123709085573325) (lf 123709085573325)) (lf 3260711)) (node (node (lf 253959) (lf 112162401222696) (lf 253959) (lf 253959)) (node (lf 62125695672337) (lf 1035944475413495872) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825364418639) (lf 7969741112153366380552) (lf 69825364418639) (lf 69825364418639)) (lf 3441003)) (node (node (lf 1252047976952643590) (lf 837764095804915756) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1126004372998078618) (lf 126458065305702) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630361895557480490) (lf 7674737332057157451802) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 92368305733672)) (node (node (lf 1335331) (lf 963886880570130484) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1130500272888872972) (lf 44535120453701) (lf 44535120453701)) (lf 8121147495) (lf 1116998270033264704))) (node (node (node (lf 7231862348606289805445) (lf 1116998271174115392) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 126458871070822) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 1130511271360757822) (lf 14430134419) (lf 14430134419)) (lf 3375413)) (node (node (lf 3288473613) (lf 7896071247040891846696) (lf 3288473613) (lf 3288473613)) (node (lf 864788446778294416) (lf 8486529200181396406336) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 7181475939) (lf 8191246156226359771144) (lf 7181475939) (lf 7181475939)) (lf 3408249)) (node (node (lf 1777813) (lf 1026937274816561196) (lf 1777813) (lf 1777813)) (node (lf 105565935583390) (lf 1080981565830152278) (lf 105565935583390) (lf 105565935583390)) (node (lf 69826438291535) (lf 7969849215037097885734) (lf 69826438291535) (lf 69826438291535)) (lf 98965375221812)) (node (node (lf 55528894308389) (lf 1080987067951743028) (lf 55528894308389) (lf 55528894308389)) (node (lf 927853687049044106) (lf 1130517865612050452) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056379) (lf 126458065379430))) (node (node (node (lf 9740205152083120300038) (lf 117658214023254) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 954868686601584698) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881991) (lf 1130534361642156102) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 1543675923) (lf 123156577468456) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 15033417800) (lf 12550824083) (lf 12550824083)) (node (lf 15369543845) (lf 7305676342096147333132) (lf 15369543845) (lf 15369543845)) (lf 92369446821928)) (node (node (lf 10537312397) (lf 1080958476085968940) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 1117018060370149476) (lf 13624729795) (lf 13624729795)) (node (lf 16175194321) (lf 7674728344649111994430) (lf 16175194321) (lf 16175194321)) (lf 117659959124054)) (node (node (lf 125906229502117) (lf 123157786050618) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062963875027697804) (lf 1130493676758532122) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3350935) (lf 15033491582))))) (node (node (node (node (node (lf 286725) (lf 126450951569419) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 102266796228666) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436465223) (lf 1130511268944838682) (lf 5436465223) (lf 5436465223)) (lf 3211529)) (node (node (lf 106507) (lf 136354475507832) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 102263037689914) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8191327264458147414166) (lf 1130525566220091472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260743)) (node (node (lf 14161191059) (lf 1035920280386322472) (lf 14161191059) (lf 14161191059)) (node (lf 134152566751396) (lf 15034122444) (lf 134152566751396) (lf 134152566751396)) (node (lf 13208400242012121219110) (lf 7969786150348663422988) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 12215091339)) (node (node (lf 6375596059) (lf 1116987274044571692) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 1080990362862747750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132507057660081) (lf 8191246185913173721150) (lf 132507057660081) (lf 132507057660081)) (lf 12214952042))) (node (node (node (lf 1597575) (lf 94568469839916) (lf 1597575) (lf 1597575)) (node (lf 1035927981128999046) (lf 126456051843144) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14966972615) (lf 1130496976098770982) (lf 14966972615) (lf 14966972615)) (lf 3162391)) (node (node (lf 112711552966797) (lf 819754099502645288) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 116561118036032) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 7969687068957837836296) (lf 16711950553) (lf 16711950553)) (lf 3318163)) (node (node (lf 12147925125) (lf 810742499382820908) (lf 12147925125) (lf 12147925125)) (node (lf 171528109326376) (lf 117661972283478) (lf 171528109326376) (lf 171528109326376)) (node (lf 16711983273) (lf 7969849206241004863510) (lf 16711983273) (lf 16711983273)) (lf 100066833522728)) (node (node (lf 1843359) (lf 1008911881727377460) (lf 1843359) (lf 1843359)) (node (lf 98530627489893313900199942) (lf 1130514566271811592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056371) (lf 8781650087062056714310) (lf 2056371) (lf 2056371)) (lf 963875882433953856))) (node (node (node (lf 2483200005) (lf 126456052285542) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824393) (lf 131955623903344) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353681) (lf 1130522265135022122) (lf 132506252353681) (lf 132506252353681)) (lf 3260715)) (node (node (lf 1187975) (lf 100066833285160) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 1008923977160769600) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123160269340830) (lf 7231979435594699227144) (lf 123160269340830) (lf 123160269340830)) (lf 3408241)) (node (node (lf 14429905047) (lf 864785693569187884) (lf 14429905047) (lf 14429905047)) (node (lf 69823350956079) (lf 131955623444592) (lf 69823350956079) (lf 69823350956079)) (node (lf 15906676909) (lf 8191102056431446442020) (lf 15906676909) (lf 15906676909)) (lf 1035922479140667403)) (node (node (lf 11476967587) (lf 1080980470881976372) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 1103500665357533196) (lf 48933166964745) (lf 48933166964745)) (lf 16712130791) (lf 126450682888203))) (node (node (node (lf 581639) (lf 15034056860) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 1035953270835429476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1098995421161226388) (lf 1130525565012131902) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309881)) (node (node (lf 9731940489) (lf 116559507423272) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 9150666030031676768320) (lf 1466419) (lf 1466419)) (node (lf 15369789603) (lf 8781623031379431981064) (lf 15369789603) (lf 15369789603)) (lf 3187075)) (node (node (lf 3959676955) (lf 9150548925446248644652) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 125359358984292) (lf 175926223028272) (lf 175926223028272)) (node (lf 16108085478) (lf 8191246172719034187814) (lf 16108085478) (lf 16108085478)) (lf 1026919680415924276)) (node (node (lf 99517145063587) (lf 1026919679543509044) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082885) (lf 1130494776001740822) (lf 114912724082885) (lf 114912724082885)) (lf 1720444884563640382) (lf 117656200593419)))) (node (node (node (node (lf 286731) (lf 126452293746699) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 963875885588070464) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 1130522264061280282) (lf 6375989323) (lf 6375989323)) (lf 3178765)) (node (node (lf 1155211) (lf 6641602578033813061672) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 123159530913850) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 1130534363252768862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195211)) (node (node (lf 14161240211) (lf 1116985074618548264) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 123159665279062) (lf 105015642841255) (lf 105015642841255)) (node (lf 16040911015) (lf 8191264172823892541452) (lf 16040911015) (lf 16040911015)) (lf 15033663499)) (node (node (lf 1302683) (lf 116560447832116) (lf 1302683) (lf 1302683)) (node (lf 125907840311491) (lf 136347898544234) (lf 125907840311491) (lf 125907840311491)) (node (lf 811059) (lf 8781587032269226901566) (lf 811059) (lf 811059)) (lf 136351656640523))) (node (node (node (lf 1335443) (lf 123157383184436) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 14228750518) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 1130512369261789222) (lf 1712209) (lf 1712209)) (lf 3293463)) (node (node (lf 139275) (lf 7896017203845363302440) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 116561924325440) (lf 7449468967) (lf 7449468967)) (node (lf 778267) (lf 7674584199774221926408) (lf 778267) (lf 778267)) (lf 3424613)) (node (node (lf 117108525670533) (lf 116560447766572) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 131956429455472) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354878750888) (lf 7674737329858134196246) (lf 136354878750888) (lf 136354878750888)) (lf 116559507939368)) (node (node (lf 12953297041) (lf 116560312729652) (lf 12953297041) (lf 12953297041)) (node (lf 98531217821735768159698950) (lf 1130525561388253192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9224480056518695862450) (lf 123158188318784))) (node (node (node (lf 13221568645) (lf 12215091326) (lf 13221568645) (lf 13221568645)) (node (lf 11879653541) (lf 1026938374999277654) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069898653840) (lf 1130511270421233712) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3440941)) (node (node (lf 1695883) (lf 8486340035802906968104) (lf 1695883) (lf 1695883)) (node (lf 97318390276241) (lf 963875881829974080) (lf 97318390276241) (lf 97318390276241)) (node (lf 123710025179345) (lf 8781505937789120135176) (lf 123710025179345) (lf 123710025179345)) (lf 3359091)) (node (node (lf 1237141) (lf 1035922479140896812) (lf 1237141) (lf 1237141)) (node (lf 11732417495893935505438) (lf 123159664476246) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 62129856929895) (lf 7969885242734605287460) (lf 62129856929895) (lf 62129856929895)) (lf 1116987274648551468)) (node (node (lf 12013887651) (lf 8412679166894570913844) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 1130485979774369812) (lf 48933703852041) (lf 48933703852041)) (lf 16577781943) (lf 15034056715))) (node (node (node (lf 1630343) (lf 15034122396) (lf 1630343) (lf 1630343)) (node (lf 94569476931722) (lf 1080990366620844134) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775720983) (lf 1130517868833275972) (lf 52232775720983) (lf 52232775720983)) (lf 3211583)) (node (node (lf 1187977) (lf 123159530766376) (lf 1187977) (lf 1187977)) (node (lf 12550840499) (lf 14227947592) (lf 12550840499) (lf 12550840499)) (node (lf 195719848542276) (lf 7010456379322219577356) (lf 195719848542276) (lf 195719848542276)) (lf 3383707)) (node (node (lf 711654513434574986) (lf 123156846067756) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 131956428636266) (lf 4765294659) (lf 4765294659)) (node (lf 1974385) (lf 7969786166841337839658) (lf 1974385) (lf 1974385)) (lf 102266795671563)) (node (node (lf 99517413531813) (lf 9150666023434607001652) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886871693) (lf 1130511268676403222) (lf 130305886871693) (lf 130305886871693)) (lf 3195139) (lf 126458870415371)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116559508111400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 105565330948160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449862223) (lf 1130496975964553252) (lf 7449862223) (lf 7449862223)) (lf 3162383)) (node (node (lf 1155085) (lf 954857690277183528) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 9150620990736868098106) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136903762043093) (lf 6124994647185017716744) (lf 136903762043093) (lf 136903762043093)) (lf 3211601)) (node (node (lf 10537312403) (lf 819754099771080748) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161174) (lf 131956429389936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16175128805) (lf 8191327227616722354196) (lf 16175128805) (lf 16175128805)) (lf 136349911933048)) (node (node (lf 10671579287) (lf 100067638591540) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 1130485978969063432) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007251) (lf 7969885260326791331908) (lf 2007251) (lf 2007251)) (lf 123157785665594))) (node (node (node (lf 1089541) (lf 102266796474426) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 13691699306) (lf 2751782921) (lf 2751782921)) (node (lf 12396716465226540187664) (lf 1130525563401519142) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3162407)) (node (node (lf 253963) (lf 837769597523804200) (lf 253963) (lf 253963)) (node (lf 35737416605737) (lf 963886881375436864) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (lf 3457383)) (node (node (lf 1237015) (lf 100067101884460) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 126458065141862) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1630363545429098570) (lf 7969741122048971030554) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1026913083346157608)) (node (node (lf 1843393) (lf 123158993993780) (lf 1843393) (lf 1843393)) (node (lf 1035941177349128326) (lf 1130493675819008012) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007221) (lf 1035933476472012864))) (node (node (node (lf 11074183301) (lf 116561118724160) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 1117010367546851414) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1130522265537675312) (lf 14295916739) (lf 14295916739)) (lf 3244337)) (node (node (lf 927828394321723526) (lf 864783492264230952) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 132503030833297) (lf 1080987068757049408) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709958062288) (lf 8191237149027105013768) (lf 123709958062288) (lf 123709958062288)) (lf 3539315)) (node (node (lf 1777815) (lf 1117004869317623852) (lf 1777815) (lf 1777815)) (node (lf 106115691405471) (lf 9150611998930776129622) (lf 106115691405471) (lf 106115691405471)) (node (lf 69826438324327) (lf 7969786164642314584102) (lf 69826438324327) (lf 69826438324327)) (lf 100067638829108)) (node (node (lf 55528894275619) (lf 1026943872423198772) (lf 55528894275619) (lf 55528894275619)) (node (lf 7181262915) (lf 1130500273425743892) (lf 7181262915) (lf 7181262915)) (lf 206716307161176) (lf 15034122375))) (node (node (node (lf 9740205138888510980100) (lf 136353670201464) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 12214845546) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 1130514570432561222) (lf 52232641372183) (lf 52232641372183)) (lf 3375425)) (node (node (lf 1712273) (lf 1008923975550156840) (lf 1712273) (lf 1712273)) (node (lf 12282388643) (lf 125359358771272) (lf 12282388643) (lf 12282388643)) (node (lf 195719848296484) (lf 7969732107153134878732) (lf 195719848296484) (lf 195719848296484)) (lf 3506559)) (node (node (lf 10537361557) (lf 8855473077860397006892) (lf 10537361557) (lf 10537361557)) (node (lf 13624713411) (lf 136354475262072) (lf 13624713411) (lf 13624713411)) (node (lf 1657386792661942320) (lf 7969885249331675054128) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 12214919240)) (node (node (lf 125906229469349) (lf 112162669772858) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886822541) (lf 1130522263792844822) (lf 130305886822541) (lf 130305886822541)) (lf 3285391) (lf 136354475335800)))) (node (node (node (node (lf 1335429) (lf 112161730035756) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 14228570184) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 1130514568150859812) (lf 16040730831) (lf 16040730831)) (lf 3293455)) (node (node (lf 112711552868493) (lf 774711501998358568) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 102263037968442) (lf 3288719403) (lf 3288719403)) (node (lf 16711885015) (lf 7969669054559328321544) (lf 16711885015) (lf 16711885015)) (lf 3359063)) (node (node (lf 117108525670547) (lf 7896017206044386557996) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362510377) (lf 123159665344598) (lf 4362510377) (lf 4362510377)) (node (lf 16175128745) (lf 8191102048734865047574) (lf 16175128745) (lf 16175128745)) (lf 774711497837576199)) (node (node (lf 14966841503) (lf 864790089333997620) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1130496974085505032) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023635) (lf 7969930297422576746566) (lf 2023635) (lf 2023635)) (lf 102263910383674))) (node (node (node (lf 4630585349) (lf 14228570268) (lf 4630585349) (lf 4630585349)) (node (lf 3288670217) (lf 15034122422) (lf 3288670217) (lf 3288670217)) (node (lf 132505178595533) (lf 1130511270018580522) (lf 132505178595533) (lf 132505178595533)) (lf 3309863)) (node (node (lf 385055) (lf 116560447733800) (lf 385055) (lf 385055)) (node (lf 62126769446953) (lf 116561118314560) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825364418591) (lf 8191102041038283653128) (lf 69825364418591) (lf 69825364418591)) (lf 3457387)) (node (node (lf 1252047977422446598) (lf 837764097147093036) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1126004372998013082) (lf 131955623329898) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16175177957) (lf 7969885237237047148570) (lf 16175177957) (lf 16175177957)) (lf 1116985075893731368)) (node (node (lf 2617548835) (lf 123159530864692) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 1130507969470382092) (lf 48933166964805) (lf 48933166964805)) (lf 8121147479) (lf 105562176995392))) (node (node (node (lf 1105927) (lf 13691486280) (lf 1105927) (lf 1105927)) (node (lf 58827831861283) (lf 15033876586) (lf 58827831861283) (lf 58827831861283)) (node (lf 963886882651390098) (lf 1130512370872401982) (lf 963886882651390098) (lf 963886882651390098)) (lf 3391797)) (node (node (lf 5435957261) (lf 1008911880922071080) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564863656) (lf 9150611986836148224064) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7181492323) (lf 8781541966586139164680) (lf 7181492323) (lf 7181492323)) (lf 3424633)) (node (node (lf 14563844233) (lf 116559776301100) (lf 14563844233) (lf 14563844233)) (node (lf 105565935550622) (lf 117656200757334) (lf 105565935550622) (lf 105565935550622)) (node (lf 110620845065368920025317422) (lf 7305793449980110340134) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 116560313278516)) (node (node (lf 55528894341157) (lf 1117015864970772532) (lf 55528894341157) (lf 55528894341157)) (node (lf 927853687049044106) (lf 1130525562193559572) (lf 927853687049044106) (lf 927853687049044106)) (lf 2056429) (lf 126458065109003))) (node (node (node (lf 11342520453) (lf 125359359230052) (lf 11342520453) (lf 11342520453)) (node (lf 26941055082509) (lf 1008911882130030650) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 1130517869235929162) (lf 122610110881943) (lf 122610110881943)) (lf 3195205)) (node (node (lf 1812111379) (lf 1080987067146436648) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1117018059967332424) (lf 1482805) (lf 1482805)) (node (lf 9003074083391570215076) (lf 7453250294686092181516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 94568470110252)) (node (node (lf 86321998758028) (lf 1116987273641803820) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 1080990361923174502) (lf 14161600707) (lf 14161600707)) (node (lf 16175194289) (lf 7969876249829001691198) (lf 16175194289) (lf 16175194289)) (lf 15033876615)) (node (node (lf 125905692565637) (lf 1026922981836488762) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 1130494776270176282) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3449251) (lf 15033417739))))) (node (node (node (node (node (lf 548869) (lf 1080990361923141643) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 105565330669632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376005711) (lf 1130512368456482842) (lf 6376005711) (lf 6376005711)) (lf 3227913)) (node (node (lf 221195) (lf 15033663614) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1035940076964331578) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571222) (lf 1130534362313244752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293511)) (node (node (lf 10403111059) (lf 8855473075661373751336) (lf 10403111059) (lf 10403111059)) (node (lf 134152566751380) (lf 126458065944678) (lf 134152566751380) (lf 134152566751380)) (node (lf 13208400238163494748198) (lf 7453340366678639755276) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 13691486347)) (node (node (lf 4228112407) (lf 864791196093382708) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 1117019159881777254) (lf 1613893) (lf 1613893)) (node (lf 16174948529) (lf 8781541996272953114686) (lf 16174948529) (lf 16174948529)) (lf 131953610252400))) (node (node (node (lf 1204363) (lf 100067639001140) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 131953610063944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 1130500274633703462) (lf 16040714439) (lf 16040714439)) (lf 3211543)) (node (node (lf 6346382602072256233604) (lf 810740296735686696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 123158187802688) (lf 4228243499) (lf 4228243499)) (node (lf 1117015867454570708) (lf 6125057697579801018376) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3514795)) (node (node (lf 14295408773) (lf 837769597792239660) (lf 14295408773) (lf 14295408773)) (node (lf 171531867521076) (lf 125359359688804) (lf 171531867521076) (lf 171531867521076)) (node (lf 16712081577) (lf 8191210135125922136086) (lf 16712081577) (lf 16712081577)) (lf 100066832744459)) (node (node (lf 1286289) (lf 8412580087702768582708) (lf 1286289) (lf 1286289)) (node (lf 98531217785703672605851654) (lf 1130517864806744072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859795) (lf 8781650092559614853200) (lf 1859795) (lf 1859795)) (lf 963875879145439243))) (node (node (node (lf 9463472261) (lf 12215091306) (lf 9463472261) (lf 9463472261)) (node (lf 11879653543) (lf 136353670414456) (lf 11879653543) (lf 11879653543)) (node (lf 1080987069898670284) (lf 1130525563669954602) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3309867)) (node (node (lf 1302673) (lf 1116992774421282856) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491159056) (lf 8412679173491640680512) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123160269275294) (lf 7305766411889671651336) (lf 123160269275294) (lf 123160269275294)) (lf 3441009)) (node (node (lf 118209782145171) (lf 9150449846254446313516) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956063) (lf 136353669955704) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906480301) (lf 7969759141945038684196) (lf 15906480301) (lf 15906480301)) (lf 1035922481624170540)) (node (node (lf 11476983971) (lf 1117009267901005876) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 1130522263121756172) (lf 48933703852101) (lf 48933703852101)) (lf 16712130775) (lf 131950455947336))) (node (node (node (lf 1122439) (lf 126457528680550) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 1080989267109216356) (lf 102815948431523) (lf 102815948431523)) (node (lf 1098997070629994644) (lf 1130534361105285182) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3359035)) (node (node (lf 1187981) (lf 116561924128808) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 14228750408) (lf 3959857203) (lf 3959857203)) (node (lf 15504007363) (lf 6272568601973985820684) (lf 15504007363) (lf 15504007363)) (lf 3219847)) (node (node (lf 10404224882845061103626) (lf 963864886713696300) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953575601) (lf 1080990369439416422) (lf 12953575601) (lf 12953575601)) (node (lf 16108085454) (lf 7969930279830390702118) (lf 16108085454) (lf 16108085454)) (lf 1035926877187244043)) (node (node (lf 125905424130211) (lf 9150620987438333214772) (lf 125905424130211) (lf 125905424130211)) (node (lf 114912724082829) (lf 1130496975025029142) (lf 114912724082829) (lf 114912724082829)) (lf 1720444884563509310) (lf 125359359058020)))) (node (node (node (node (lf 286739) (lf 131948912394247) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 123158188703808) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731147) (lf 1130525562596212762) (lf 7449731147) (lf 7449731147)) (lf 3195149)) (node (node (lf 1269899) (lf 819749701456068648) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 963872583295090746) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 7305541231908302716936) (lf 1777753) (lf 1777753)) (lf 3293515)) (node (node (lf 7748434236364146507923) (lf 92367433318440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 125359359623268) (lf 105015642742935) (lf 105015642742935)) (node (lf 15503777959) (lf 8781559983183671934988) (lf 15503777959) (lf 15503777959)) (lf 15033663627)) (node (node (lf 1302679) (lf 963870387895713844) (lf 1302679) (lf 1302679)) (node (lf 125908377182403) (lf 1117024657439916144) (lf 125908377182403) (lf 125908377182403)) (node (lf 1666396739890462770) (lf 8191327250706466537534) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12214919294))) (node (node (node (lf 1597587) (lf 1026919681556774964) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 117661435871318) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434569) (lf 1130514568285077542) (lf 62127843434569) (lf 62127843434569)) (lf 3195163)) (node (node (lf 139271) (lf 1008905283852206120) (lf 139271) (lf 139271)) (node (lf 7449600047) (lf 123158994092096) (lf 7449600047) (lf 7449600047)) (node (lf 614427) (lf 7969732104954111623176) (lf 614427) (lf 614427)) (lf 3457381)) (node (node (lf 117110136348821) (lf 123157517533228) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814629418) (lf 136354475966584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136355549855912) (lf 7969885235038023893014) (lf 136355549855912) (lf 136355549855912)) (lf 963862688294420520)) (node (node (lf 15101075613) (lf 123157382496308) (lf 15101075613) (lf 15101075613)) (node (lf 127008023044291) (lf 1130534357481406472) (lf 127008023044291) (lf 127008023044291)) (lf 2040053) (lf 123158187737099))) (node (node (node (lf 10000375941) (lf 116560716070970) (lf 10000375941) (lf 10000375941)) (node (lf 11342749833) (lf 1035945574254035030) (lf 11342749833) (lf 11342749833)) (node (lf 1728595) (lf 1130512369932877872) (lf 1728595) (lf 1728595)) (lf 3457325)) (node (node (lf 1302663) (lf 837761896781660200) (lf 1302663) (lf 1302663)) (node (lf 132503030833321) (lf 1026943873228505152) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101321433) (lf 7305793433487435923464) (lf 15101321433) (lf 15101321433)) (lf 3391859)) (node (node (lf 10134659209) (lf 1116987273641525292) (lf 10134659209) (lf 10134659209)) (node (lf 11732696719620923834398) (lf 1080987070233444438) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69826572574827) (lf 7969930278730879074340) (lf 69826572574827) (lf 69826572574827)) (lf 94566456066055)) (node (node (lf 15235113123) (lf 8486466143189543338036) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 1130488178797658132) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16577650871) (lf 15034056843))) (node (node (node (lf 1122313) (lf 125358553923684) (lf 1122313) (lf 1122313)) (node (lf 102266125508746) (lf 126456052039782) (lf 102266125508746) (lf 102266125508746)) (node (lf 48934106488855) (lf 1130522266879852612) (lf 48934106488855) (lf 48934106488855)) (lf 3244351)) (node (node (lf 11879456905) (lf 1026937274548125736) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 131955623329864) (lf 12148170915) (lf 12148170915)) (node (lf 195719848542244) (lf 7453178237092054122508) (lf 195719848542244) (lf 195719848542244)) (lf 3408255)) (node (node (lf 837756402579759242) (lf 9150611975841031946284) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 5033730115) (lf 136354475212906) (lf 5033730115) (lf 5033730115)) (node (lf 62129856716849) (lf 7969849217236121141290) (lf 62129856716849) (lf 62129856716849)) (lf 105565331185728)) (node (node (lf 95119098552453) (lf 1116991672091082804) (lf 95119098552453) (lf 95119098552453)) (node (lf 130306155323589) (lf 1130512368188047382) (lf 130306155323589) (lf 130306155323589)) (lf 3219847) (lf 15033253899)))) (node (node (node (node (lf 1106053) (lf 123156577878056) (lf 1106053) (lf 1106053)) (node (lf 100616656707747) (lf 1116998272918945856) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027448523) (lf 1130500274499485732) (lf 14027448523) (lf 14027448523)) (lf 3211535)) (node (node (lf 9887652990688889487364) (lf 7895981175048344272936) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693907596) (lf 1035930177333149754) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384981) (lf 7231799291609604079624) (lf 14564384981) (lf 14564384981)) (lf 3244369)) (node (node (lf 12147925139) (lf 6862999537914772619308) (lf 12147925139) (lf 12147925139)) (node (lf 1107986125593821334) (lf 136354475901048) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711999717) (lf 7305658333195195957270) (lf 16711999717) (lf 16711999717)) (lf 136349911810059)) (node (node (lf 12819095707) (lf 1116992775226589236) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1130488177992351752) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007219) (lf 7969930296323065118788) (lf 2007219) (lf 2007219)) (lf 102261695397895))) (node (node (node (lf 872488965) (lf 105565331357760) (lf 872488965) (lf 872488965)) (node (lf 3288670245) (lf 136353133543544) (lf 3288670245) (lf 3288670245)) (node (lf 1513271052884099088) (lf 1130534359494672422) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3211559)) (node (node (lf 385035) (lf 864791195288076328) (lf 385035) (lf 385035)) (node (lf 62125695672361) (lf 123159530963008) (lf 62125695672361) (lf 62125695672361)) (node (lf 8523604055) (lf 7305658325498614562824) (lf 8523604055) (lf 8523604055)) (lf 3359083)) (node (node (lf 1252017190627065862) (lf 918836590108164140) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015911276715) (lf 1080990368634110054) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630363545429098538) (lf 8781415875692177211418) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1035920282332479528)) (node (node (lf 15101075601) (lf 1026932877306921012) (lf 15101075601) (lf 15101075601)) (node (lf 1035945575395639430) (lf 1130494775330652172) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023543) (lf 105562176831552))) (node (node (node (lf 13221666949) (lf 123158188490816) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 117659959017558) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916691) (lf 1130525564072607792) (lf 14295916691) (lf 14295916691)) (lf 3309873)) (node (node (lf 1187857) (lf 918839888374661160) (lf 1187857) (lf 1187857)) (node (lf 132504104607913) (lf 1117015865776078912) (lf 132504104607913) (lf 132504104607913)) (node (lf 1859683) (lf 7674737322161552801800) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 14563860617) (lf 963886880033259564) (lf 14563860617) (lf 14563860617)) (node (lf 106115691372703) (lf 9150621006130030886998) (lf 106115691372703) (lf 106115691372703)) (node (lf 61030076833871) (lf 8191147093527231856678) (lf 61030076833871) (lf 61030076833871)) (lf 100067638149131)) (node (node (lf 29140078370853) (lf 1035951071677956148) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175328513094792527882) (lf 1130507970007253012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130777) (lf 15034122379))) (node (node (node (lf 79791760605864921497911300) (lf 14228357246) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 131953610178672) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151174) (lf 1130517868967493702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3408193)) (node (node (lf 14027202705) (lf 1026943871617892392) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 15033253960) (lf 12282388627) (lf 12282388627)) (node (lf 15906676933) (lf 7453232280287582666764) (lf 15906676933) (lf 15906676933)) (lf 3539327)) (node (node (lf 10537361549) (lf 9150620983040286703660) (lf 10537361549) (lf 10537361549)) (node (lf 14161584323) (lf 9150621013826612281444) (lf 14161584323) (lf 14161584323)) (node (lf 202317723467824) (lf 7969930285327948841008) (lf 202317723467824) (lf 202317723467824)) (lf 14228570247)) (node (node (lf 125905424130181) (lf 116560716283962) (lf 125905424130181) (lf 125905424130181)) (node (lf 1062963875027697860) (lf 1130525562327777302) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3293443) (lf 136354475212811)))) (node (node (node (node (lf 1597573) (lf 963864888726962220) (lf 1597573) (lf 1597573)) (node (lf 819747502366670982) (lf 117659958689864) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893198023) (lf 1130517866685792292) (lf 13893198023) (lf 13893198023)) (lf 3326223)) (node (node (lf 95118293049477) (lf 8855211866882985787432) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 9150666026733141884986) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930389) (lf 8191029983444245594120) (lf 136904298930389) (lf 136904298930389)) (lf 3391835)) (node (node (lf 117110136283283) (lf 1008905284120641580) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705077) (lf 117661972119638) (lf 8120705077) (lf 8120705077)) (node (lf 16711999657) (lf 7305703369191469744150) (lf 16711999657) (lf 16711999657)) (lf 774711497837576203)) (node (node (lf 1302685) (lf 918839889179967540) (lf 1302685) (lf 1302685)) (node (lf 1026937276964839556) (lf 1130500272620437512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023603) (lf 8191291226307494019142) (lf 2023603) (lf 2023603)) (lf 105562176553024))) (node (node (node (lf 1409392645) (lf 117659959263318) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824421) (lf 125358554136676) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353741) (lf 1130512369530224682) (lf 132506252353741) (lf 132506252353741)) (lf 3162411)) (node (node (lf 647199) (lf 963870387090407464) (lf 647199) (lf 647199)) (node (lf 91880723694654925561987088) (lf 1080980471687282752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123710025162911) (lf 7305703361494888349704) (lf 123710025162911) (lf 123710025162911)) (lf 3244399)) (node (node (lf 10256777031044682629126) (lf 864785691287486508) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126002723126591642) (lf 136353669906538) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16175177933) (lf 6494001601647080685604) (lf 16175177933) (lf 16175177933)) (lf 810742500255236140)) (node (node (lf 2885984291) (lf 1026937275353432116) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1130512367516958732) (lf 40136939708425) (lf 40136939708425)) (lf 8523800679) (lf 117656804573256))) (node (node (node (lf 73735) (lf 15033663560) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 131956429209712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1098997070630109380) (lf 1130514569895690302) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3522869)) (node (node (lf 3288473609) (lf 8412580081105698816040) (lf 3288473609) (lf 3288473609)) (node (lf 1080961228892078224) (lf 1026926276613275712) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6913024035) (lf 7969930263337716285448) (lf 6913024035) (lf 6913024035)) (lf 3449251)) (node (node (lf 1777801) (lf 1008923975818592300) (lf 1777801) (lf 1777801)) (node (lf 105015844192414) (lf 1035953273654001764) (lf 105015844192414) (lf 105015844192414)) (node (lf 110621361574202983892762670) (lf 7969876236634862157862) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 963869285632622644)) (node (node (lf 55528894275589) (lf 123157382938676) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263389532298) (lf 1130534358286712852) (lf 113263389532298) (lf 113263389532298)) (lf 16779215084) (lf 136353670062200))) (node (node (node (lf 11342585993) (lf 126458870857830) (lf 11342585993) (lf 11342585993)) (node (lf 1351106279510458404) (lf 864793390150582330) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311441649815) (lf 1130522267282505802) (lf 119311441649815) (lf 119311441649815)) (lf 3162439)) (node (node (lf 1812127763) (lf 1117015864165466152) (lf 1812127763) (lf 1812127763)) (node (lf 3557187621) (lf 131948912394312) (lf 3557187621) (lf 3557187621)) (node (lf 1892455) (lf 7969759128750899150860) (lf 1892455) (lf 1892455)) (lf 98966516588596)) (node (node (lf 1302559) (lf 94566456573996) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1117019159479009382) (lf 15235342531) (lf 15235342531)) (node (lf 132507191877809) (lf 8781532989073698357310) (lf 132507191877809) (lf 132507191877809)) (lf 125356540485732)) (node (node (lf 125906229436549) (lf 1035930181091246138) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062963875027648652) (lf 1130496975293464602) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3482023) (lf 1035953265466703883))))) (node (node (node (node (node (lf 286727) (lf 1117019159478976523) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 112163072426048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449747535) (lf 1130514567479771162) (lf 7449747535) (lf 7449747535)) (lf 3293449)) (node (node (lf 352267) (lf 1117018062383415396) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 112162669150266) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076770979996205891734) (lf 1130525566756962392) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3342663)) (node (node (lf 14161207443) (lf 1035920281728499752) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 14228750442) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 13208400242012120989734) (lf 7453376395475658784780) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 14228357255)) (node (node (lf 6375596055) (lf 100067638313012) (lf 6375596055) (lf 6375596055)) (node (lf 1459205866317692932) (lf 1117024657037197418) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1085498367919390896) (lf 7969903271426765963326) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131953610285168))) (node (node (node (lf 1335435) (lf 112162266906676) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 136351656640584) (lf 1384489) (lf 1384489)) (node (lf 16040845519) (lf 1130507971215212582) (lf 16040845519) (lf 16040845519)) (lf 3227927)) (node (node (lf 7526974222789667537028) (lf 918833291304796200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1026926274868215872) (lf 7449468971) (lf 7449468971)) (node (lf 778323) (lf 6493992579054663139336) (lf 778323) (lf 778323)) (lf 3375461)) (node (node (lf 14295670933) (lf 864791195556511788) (lf 14295670933) (lf 14295670933)) (node (lf 171531867521064) (lf 126458871316582) (lf 171531867521064) (lf 171531867521064)) (node (lf 136355549855972) (lf 7305793441184017317910) (lf 136355549855972) (lf 136355549855972)) (lf 864783496760524840)) (node (node (lf 1581213) (lf 8486367063997741006900) (lf 1581213) (lf 1581213)) (node (lf 98531217821732469624815622) (lf 1103500665089097736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859763) (lf 8781650096957661364312) (lf 1859763) (lf 1859763)) (lf 963875882702389312))) (node (node (node (lf 10000343173) (lf 131953610424432) (lf 10000343173) (lf 10000343173)) (node (lf 11342766217) (lf 14228570238) (lf 11342766217) (lf 11342766217)) (node (lf 1080978823360118928) (lf 1130534359763107882) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3375405)) (node (node (lf 1695889) (lf 100066833449000) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645356941328) (lf 8486466149786613104704) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1008928926440472734) (lf 7674701293364533772296) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457393)) (node (node (lf 118209782210711) (lf 116559775858732) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823216705583) (lf 1026943874704900182) (lf 69823216705583) (lf 69823216705583)) (node (lf 1080994217999302828) (lf 7969786163542802956324) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 94567328989228)) (node (node (lf 12013854883) (lf 116560313172020) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 1130525561656688652) (lf 44535120437257) (lf 44535120437257)) (lf 16712130743) (lf 9060728904))) (node (node (node (lf 1237127) (lf 131955086819440) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 125356540412004) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1761367) (lf 1130512371275055172) (lf 1761367) (lf 1761367)) (lf 3473723)) (node (node (lf 11879456909) (lf 1117004869049188392) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 15034056776) (lf 3959840787) (lf 3959840787)) (node (lf 15504007331) (lf 7453160222693544607756) (lf 15504007331) (lf 15504007331)) (lf 3416479)) (node (node (lf 102815008792731) (lf 1026943871886327852) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953567408) (lf 1117019166458445926) (lf 12953567408) (lf 12953567408)) (node (lf 131957436235982) (lf 8191291208715307974694) (lf 131957436235982) (lf 131957436235982)) (lf 1116991672963498036)) (node (node (lf 125905692565667) (lf 1116991671688314932) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871749) (lf 1130500273559961622) (lf 130305886871749) (lf 130305886871749)) (lf 1720444884026638398) (lf 125359359090788)))) (node (node (node (node (lf 548883) (lf 774711505353801768) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1026926280371372096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 1130534358689366042) (lf 6375989319) (lf 6375989319)) (lf 3244301)) (node (node (lf 1400971) (lf 6862963506918730334248) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 1035930175990972474) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882121) (lf 7674476113383164837896) (lf 66526426882121) (lf 66526426882121)) (lf 3342667)) (node (node (lf 1220629) (lf 9150666016837537234984) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 126458871251046) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 131407143297191) (lf 7305586274501646270484) (lf 131407143297191) (lf 131407143297191)) (lf 126454307012619)) (node (node (lf 1564831) (lf 123157517598772) (lf 1564831) (lf 1564831)) (node (lf 125908377247941) (lf 1130480481410842632) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023669) (lf 8781623061066245931070) (lf 2023669) (lf 2023669)) (lf 12214845451))) (node (node (node (lf 1597603) (lf 98966516351028) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 15034056886) (lf 3288670247) (lf 3288670247)) (node (lf 62127843385361) (lf 1130517866820010022) (lf 62127843385361) (lf 62127843385361)) (lf 3244315)) (node (node (lf 253969) (lf 8412526037910170271784) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1026932878112227392) (lf 1450033) (lf 1450033)) (node (lf 6375956507) (lf 8191093033839028895752) (lf 6375956507) (lf 6375956507)) (lf 3359079)) (node (node (lf 117110136283269) (lf 1026920782142144556) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 15034122366) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136355549839528) (lf 8191246163922941165590) (lf 136355549839528) (lf 136355549839528)) (lf 123156577706024)) (node (node (lf 1581201) (lf 1026919677798449204) (lf 1581201) (lf 1581201)) (node (lf 127008023109831) (lf 1130485979237498892) (lf 127008023109831) (lf 127008023109831)) (lf 2007269) (lf 123158188351552))) (node (node (node (lf 11074117765) (lf 123157785837626) (lf 11074117765) (lf 11074117765)) (node (lf 11879653513) (lf 117659958853718) (lf 11879653513) (lf 11879653513)) (node (lf 712787) (lf 1130514568956166192) (lf 712787) (lf 712787)) (lf 3178801)) (node (node (lf 1695879) (lf 8855274917277769089064) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 1035951072483262528) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101321425) (lf 7674728314962298044424) (lf 15101321425) (lf 15101321425)) (lf 3424627)) (node (node (lf 14563860629) (lf 94566456295468) (lf 14563860629) (lf 14563860629)) (node (lf 11732696719070832476190) (lf 1117015867252473942) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69826572574823) (lf 8191327236412815376420) (lf 69826572574823) (lf 69826572574823)) (lf 94567060717612)) (node (node (lf 8338730055520019054755) (lf 963869283418030132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1130494775867523092) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 126457528238091))) (node (node (node (lf 40134926016521) (lf 14228357226) (lf 40134926016521) (lf 40134926016521)) (node (lf 837764100167843978) (lf 131953610063978) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232641470535) (lf 1130525565414785092) (lf 52232641470535) (lf 52232641470535)) (lf 3277119)) (node (node (lf 14026940553) (lf 116559507701800) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 136353669906504) (lf 12148170899) (lf 12148170899)) (node (lf 1603336999258325028) (lf 8191048000041778364428) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441023)) (node (node (lf 837755303000948874) (lf 1026915281496997932) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033746499) (lf 1117024664016584816) (lf 5033746499) (lf 5033746499)) (node (lf 202317723713616) (lf 8781505956480817807402) (lf 202317723713616) (lf 202317723713616)) (lf 105565330604043)) (node (node (lf 125905692598437) (lf 864793395250855994) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724033677) (lf 1130514567211335702) (lf 114912724033677) (lf 114912724033677)) (lf 3227907) (lf 131956428824688)))) (node (node (node (node (lf 1138821) (lf 1116985077034582056) (lf 1138821) (lf 1138821)) (node (lf 127004935774371) (lf 105565331112000) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027448519) (lf 1130507971080994852) (lf 14027448519) (lf 14027448519)) (lf 3244303)) (node (node (lf 1206973497100812292) (lf 1008900885805629480) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062944631225090188) (lf 1080966172667363386) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136904298930391) (lf 7305586267904576503816) (lf 136904298930391) (lf 136904298930391)) (lf 3293521)) (node (node (lf 14295408787) (lf 810742495758942252) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220062870) (lf 15034056830) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15504023721) (lf 7674593214670058078230) (lf 15504023721) (lf 15504023721)) (lf 136349911965816)) (node (node (lf 14966579355) (lf 100067638755380) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839618) (lf 1130493675550572552) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2056439) (lf 8191291225207982391364) (lf 2056439) (lf 2056439)) (lf 102263641948218))) (node (node (node (lf 1409359877) (lf 12215091272) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 13691699326) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716465226540187664) (lf 1130500274902138922) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3227943)) (node (node (lf 647179) (lf 100066833006632) (lf 647179) (lf 647179)) (node (lf 62126769446957) (lf 1026937276158738496) (lf 62126769446957) (lf 62126769446957)) (node (lf 8523603999) (lf 7674593206973476683784) (lf 8523603999) (lf 8523603999)) (lf 3391851)) (node (node (lf 10256777031044682629126) (lf 8486340038001930223660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998078634) (lf 1117019165653139558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1630363545428901930) (lf 7453340374375221149722) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035920280117379083)) (node (node (lf 1008911880251736208) (lf 1117004869854494772) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1035945575865442438) (lf 1130496974353940492) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8523817079) (lf 1116998269764829248))) (node (node (node (lf 13221798021) (lf 1026926278626541632) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 125359359443044) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 1130534360165761072) (lf 14430134467) (lf 14430134467)) (lf 3326257)) (node (node (lf 1140957193) (lf 954868685393625128) (lf 1140957193) (lf 1140957193)) (node (lf 132503030800529) (lf 123158188245056) (lf 132503030800529) (lf 132503030800529)) (node (lf 6913040483) (lf 7969885227341442498568) (lf 6913040483) (lf 6913040483)) (lf 3375481)) (node (node (lf 1220745) (lf 123159530799148) (lf 1220745) (lf 1220745)) (node (lf 105565935583414) (lf 1035945570495938646) (lf 105565935583414) (lf 105565935583414)) (node (lf 69826438324303) (lf 8781442903887011250214) (lf 69826438324303) (lf 69826438324303)) (lf 864790093830291508)) (node (node (lf 55528357437477) (lf 123157382774836) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 1130514567077117972) (lf 113813212455107) (lf 113813212455107)) (lf 136905708437720) (lf 125358553751652))) (node (node (node (lf 9740205152082650513412) (lf 123159664885846) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131661) (lf 136351656689784) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 1130525565549002822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440961)) (node (node (lf 1204243) (lf 1035951070872649768) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 136354475212872) (lf 12550824099) (lf 12550824099)) (node (lf 15906676901) (lf 7010528436916257636364) (lf 15906676901) (lf 15906676901)) (lf 15033491467)) (node (node (lf 86322065875085) (lf 1035922480751755308) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 1117018059967381604) (lf 15235326147) (lf 15235326147)) (node (lf 16175194349) (lf 7305793463174249873470) (lf 16175194349) (lf 16175194349)) (lf 117659959091286)) (node (node (lf 99517413499013) (lf 963872587053187130) (lf 99517413499013) (lf 99517413499013)) (node (lf 936861435992506508) (lf 1130534358420930582) (lf 936861435992506508) (lf 936861435992506508)) (lf 3318163) (lf 136354475368568)))) (node (node (node (node (lf 1204359) (lf 123156846313516) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 15033876552) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14966972619) (lf 1130525563267301412) (lf 14966972619) (lf 14966972619)) (lf 3195157)) (node (node (lf 112710479093893) (lf 9150359772062875484200) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 1080966173606936634) (lf 4228259887) (lf 4228259887)) (node (lf 15101272277) (lf 7305604282303086018568) (lf 15101272277) (lf 15101272277)) (lf 3473755)) (node (node (lf 12147990677) (lf 8486313016404165951532) (lf 12147990677) (lf 12147990677)) (node (lf 8120606761) (lf 1080981572541087830) (lf 8120606761) (lf 8120606761)) (node (lf 16712081637) (lf 7969786155846221561878) (lf 16712081637) (lf 16712081637)) (lf 774711504212951080)) (node (node (lf 12953313437) (lf 954868686198931508) (lf 12953313437) (lf 12953313437)) (node (lf 1630279) (lf 1130507969201946632) (lf 1630279) (lf 1630279)) (node (lf 2056419) (lf 8191327255104513048646) (lf 2056419) (lf 2056419)) (lf 105562444988480))) (node (node (node (lf 2483134469) (lf 15033876636) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 126458065764454) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085556881) (lf 1130514568553513002) (lf 123709085556881) (lf 123709085556881)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 123157517500456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191848) (lf 1117009268706312256) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123160269340878) (lf 7969786148149640167432) (lf 123160269340878) (lf 123160269340878)) (lf 3285391)) (node (node (lf 12282159251) (lf 954868685662060588) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 14228111466) (lf 1564735) (lf 1564735)) (node (lf 16175177901) (lf 7305658340891777351716) (lf 16175177901) (lf 16175177901)) (lf 837764092583575559)) (node (node (lf 2886000675) (lf 1035944474608189492) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 1130514566540247052) (lf 48933703852103) (lf 48933703852103)) (lf 8523800663) (lf 15033491528))) (node (node (node (lf 188423) (lf 14228750492) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 136354475720824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109332) (lf 1130517868430622782) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3178809)) (node (node (lf 5435957257) (lf 864783494545932328) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564863632) (lf 1116998268758081600) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15504023779) (lf 8191291192222633558024) (lf 15504023779) (lf 15504023779)) (lf 3473785)) (node (node (lf 118757323341960) (lf 8486466138791496826924) (lf 118757323341960) (lf 118757323341960)) (node (lf 1581121) (lf 1080989269927788644) (lf 1581121) (lf 1581121)) (node (lf 132507192058063) (lf 7674737338654227218470) (lf 132507192058063) (lf 132507192058063)) (lf 123157383012404)) (node (node (lf 88253503491431971867082756) (lf 8486529193584326639668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112163810721930) (lf 1130488178931875862) (lf 112163810721930) (lf 112163810721930)) (lf 69826438225983) (lf 123159664713814))) (node (node (node (lf 756683911430455428) (lf 15033663594) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351106279510458380) (lf 1035930175722291258) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 122609976533143) (lf 1130525565817438282) (lf 122609976533143) (lf 122609976533143)) (lf 3211591)) (node (node (lf 10134659219) (lf 123156577632296) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 8456585288) (lf 3557072917) (lf 3557072917)) (node (lf 61029808136231) (lf 8191120057635816423436) (lf 61029808136231) (lf 61029808136231)) (lf 12215091335)) (node (node (lf 2080595991) (lf 9150666019036560490540) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 126452293779558) (lf 14161633475) (lf 14161633475)) (node (lf 16175177937) (lf 7674737351848366751806) (lf 16175177937) (lf 16175177937)) (lf 126456052113510)) (node (node (lf 6641602578041397330052) (lf 102266796064826) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695823) (lf 1130500273828397082) (lf 1695823) (lf 1695823)) (lf 3383707) (lf 1117018061242564708))))))
set_option maxRecDepth 524288 in
private def p27715 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x311c5ee813d060a188c10385e9184218c40de82ff0086077a719c62b037e38c610685f70c7538be25a84b3031e17642d085971902024420e848b12ba12ac607816d1bff06b41ac42678b42165c4508dff04ce066c0ca8c8b181e12d42578895190210742454e2d8dda1ade37386b69c5718ec05f85f70c3538a62ec83589b7317646dc4dff8332099a48ac5d904d9099e2ec880f04ce0d62310c1a90989099e0d688968413372464540b98bb202e405d817d0c42303c0bf8bf7041238a41ae83590c9e0c341b285e9186a315c319820d1c4a37fc0dc8c470e3e099a104c621181e05fc5fb80ef1042052c11385a30b22245418282018402006c10449158bb2168c2c88c21060e07640b189148c4305f405980af01de20842ec808d02da05c40b98175003200ac07b8bdd179200f404a860d0c1e17b42f886510c4238a41138203184207640884e2982fa02ec05785d906b20d7c1b282bd18ad389e0468db89bff17640be822706b20d7c1ae80bb016602bc15e864f0ca217a42f686330cfa18346ff80cb04da311c7128c35061a2fdc0bf8c0f02da05cc0ba8bdd179200f404c4e25817602e4701c1bf041937fe0be80bd017602e46ff8c0f02fe060c5fb8c8b061a13246e48c3508ce11ec23f8c85041a322463c8011077e0e8a6ffc17d011a380c6ff84c51915380e2ec81ad02d937fe2ec818703062fdc6078db9820a05c24c1c1a7014925ee15e896d817e193c4b1c6e30c25255607082bd0c9e17a430980bf0802100c3a540ef81de17644a9c18f06b9253e02680a4929b103c205874b98f2107464046c78bb203341ae43cd879a01fa344c0690bff070410e444b8896178a077c74b01de148c4a780ef067e147c28a8689113a224445088990bfe226a344c233047230d461085fd80d2070410f45fb8bfa1b1a077c0ef130625ec3a5833f129a05745d68689113e254c289897509b616f44aa86b10bf61bbc2f149558a0225542814953913e08ec62b80f105b91a26290851712fe25d42ffc4db0b7a178c37486ef0bfe17ec36086b10ade0f0428040ef8e96123419f891b01de16ec3448964929f05745d64689893225aa1e6c5db0b3e1644024804b09f503be19f874b091a246c4a7897d0e9e176c2e986d70dbe17fc2fe86af0d12254c4c085210a2622844bb84db0a02140c4aa8bad01de10ac1dc858718e203b4025807e81df2eb42ed859f0b2232141e680ef070a01fc02484fa92ab0f041188c850b0a315a4a9c74b091a174c36d85fb0d8a1b5c2ff833f1236253c2b8856f12d6254c4bb8517114205745d683c1046231e42868c3492a71abc4a7897d09b614041d0849912c9246e2db85e3103336e42e9474b903238944bd8819191225344c1874b12fe148428989750b7a136c48d86ef0bf61ac428083c3077e0eec5d68c8518e2251e0258dca9237260c19f85e28e9720644c1833f0b42165c3a5856f0d8217fc35a86e90bce178c25984b50b12258c2998485095e06640a2881d92de303a3a5c74b129a32242ed842b077e0f141e58c7918e22eb44a98969083a25b402583f90a2e038c03f48199236050c64485a10b2220744a38e03103120762d08591091e255422f8121103925be2ec8949811a05c248dc959191216842cb830d17ee246c4a4848718f211b44ae494980d2176c2cf85910a1a25240178371043e090427d49498b42165c1d983b50846121248dc0690bb6167c2c8891b0432091c1208bad09f625b44a4491b99122fdc2d185a10b2e16444b7848718f211b444a831f123637fc4aa496f80d2176c2cf85910a1a25b410f81c109f525b61b88dcd0766108c269494997ee32242d08597090e31e423683c3129125662d1859706292086713896d12de0cfc2db85e30dd217fc36b8e290b4216444ac845f02422082714c96f0b6e12342e94e2792ce389424e89589c4b165c2c885d69c4717642b480d106b138862d884930bad07260e381c90b55387e2508dfc9c3b06ac0694e1b8b62177270cc1430629385e2dc85d29c2b16dc2f2465b8dce196a709c11f1c2316cc70844758b820e8423a4e1185d20c12707c19b06b138362e38dfc9c1717142d6849b0bad382608f8e078b5a0bac1824e058b62114424a8e038242117a700c5b105d637fe09383049bfb16b42eb46cf8d9e16326fdc41901e6034a34dc6eb0d3537e62ec833906760bdc13545778aee17726fbc5e1089715bc37486eb0d81111622280c7089537d619e8df3811e070c13543d986f20f6220ec091083a0de41f04df18b660c0a6f7c6330dc6193a19ec5d9067937b635f86289bd70bac1814de98196033c0184de7883e0f826f2c5c5097d378e21380d29bc316642d284849bbf06442604ddd9b92373a6edc0c3019a06da6ecc4cf083211226ebc5d915353756032824d00fd374e1d184311ba319f4244c6e30d210f66048841d07b1120e244859b0905373e5d184af1755371e04883731b8d373620b84c380d60dc41d944bf8986034425f4dcb80ca03bc03f4dc98322133c20c84c49b8f0f8c20a83d89b8b105c1d84dc383fa07a40184dc18db21aa637386a88b2716842c98dbf8a8a17726dec5a90b36086418a4dbb8b52166c0c98195062536e636b8db78dd61ba26dac45308aa00c26d9c1c5044936c6561848f154936be5248dad891e287a6d5ca0d064222fa6d4c2b704f9) (q (ReplayFast.packedGroup 6 0x2422491c923181a061c5ef492382fe060c5fa462392462ffc5f380fd0c4610742118c4f1c8f12bc62a46238482188a625c0050749188e626805f038201a403f8b9d026a188c2f486010cbe0c8c17d820509f2312c01d83bd00ed248e48f83ff000e090406e806900fe2e544458921882a3772003c2a1057a25ec327800700be018c2f48be517da18f420e825f0a622fba48fc085010e2ff2445c0e101ba2e92312c1c1009e168c2c88179060a09040ff40338116077c03480430bb617642d185910526391c0c7835906ba0d7c186830301ca034c7258e5302f200cc312888b05fe168c2d0810d17a62f2c5e682a102fe3952445c88b1246248410c8553123d395604283ff00be03f44bd80e101ba03bc04585a10b3e2e445ec8045082a105c0548de907de0e0a312cbf91caa1892019c0331caa397c13a8e6397fe05fc5f34e5f97fa05fc5f24e5597c205fc5fc40338bb60a4c0bc835f129e00cc5fc8625810a18924a7cbff182a2f9c5e980fd01dd05e60458179129d03be02f82ff064604d472a865e8067022c13a8bfd17ca017c07e81a7014a00cc02280ef173518961ff85db0526022c2d185a1182a2f845fc8c1300be03f472f80a9014a05e40868de906d20f5c09a8c1b0c4a14c42f68e618d160f5272fc05f006601140778b969cab1b8c3114e539caa01147294e5d846a2ffa72dc0711cb302fc4b1c9630c01395e239813c9cab176c04581df052617641ac898381ca260a729ce51182a08ec5cb4e51846a08e45ce4e478036176c04581df0526176407280a51c8e0344726c1a706b1391e04580691c7f063c06948d18bb2095c46885531195099e44d88a10aa622620efc5d91c8d010e2ed85d9008638fc045826703be21e41498e47838a09c20efc267184230d41158267184230d40dd8061008609cc2ec81df015e02ec0be887918ae0d64717c35f1c850b3e6f782bc83bf077c43c8c5683bf099c6108c35037638fc04580430bb61764157829d052609c4015874d181e0214167895501ba2eb40c781de859f176471f808b04e2008416783ff129a034c0cd8c8a92ab0a740308e2f017d1d3e31b820c84cf063c3a7420992aa25ec642894d0411077e030815117ee077c0bf82668e9f38fc021828d18ae391c5d6823b1c7e392c607874f1c8e2eb402e8043051a315c1458c47053639342f486230c66380c61a830d17ee077c727c17f0269393671f8043051a315c7238bad01ba0a2c623829b04e6176432782bd06be0d62725c1751bcd392601b80709c8f17641ae8e470b46165c0a883149c8f38fc0278065059e391611f807e9c870af46f7820c9c831b8c3194e3f808638f643c8e358bb6176414a8299015b023c05642cf8086176c2ec80c1018a0d6416780e5052a37fe14c80ad838609c2021c821188e010c43c8c5704ee2f240728821188e21e462b804304ee2f2404582751842013c0528175181e010c4108c4710f2315c13b8bc9011609d4610804f014a05e45ee80a90536063c04380fb015a37fc5fb805f02fe04d431385f10c2e02fc71a894d190238ee6458e398802074a6ffc0ad00862084623887918ae09dc5e4808b04ea308402780a501520a6c0c780871c6a32042578c8b1b9232146ff846708f6322471c847f18f138e6200836f077e018c1d1867d0bd218043488433056a01e46ea8bac9bff063c2ec8dff097d38d620e83e907ca31e46388c8500c6100c1b583b91c6a322c20f84c908ce374a71bc6e30cf938d62018063030638c605f86318c2617a43488430815b21e462b80e1190a372464580ad0c622fda43cc18f0bb20d941ac40ad896602bc056818f0086208462380870b42165c09981df026a18942f6862d02ca095c2578c81083a31e4245847310f206a45a54e2f9c62186a70ec04500fd379e2ec808d02d91d3e2ec835c8d8f168c2cb806700d20c54363474d832a25ba133c135041a096631486bf0c7103be06e80b9826a01c431186e30c01010e1338043044e03bc05c8201184208d41b28c568173063c021822701de17642d185970b220c0c18280530406070461a835d062a08cc0a68bac808702e44108c47008638a42d08597033606640ca8c8b17ee303c2578c81083a379c63c40b99042311c0218365031e0d7c4108c470bb224ec4be82590e9a021c05c8c5712aa32143a8874f0b42165c6e480f31916034c4a6841712f631e43188bf71bcf122c23989649043176440ec08f04d9010e1338043031e0d7c2ec835d061a30d403081bf0546083431985e90c9e0d9462b82bd0c63315c06e8151175909a61f283dc84cf063c7144043831e1764021835883bf03dc07e881c83a73724642404386be010c6458bf7031e099c05c80ef104217642d1859706ba0c54034821504d2311c0ef8c0f01fa07740e983690c623204411c0911bcd18c61e987470c61074e31285ed0bd6188c2f4860b01fa021c02f81d30066004c0de8c21009e08fc5e48bad01ae02520eec05f0269074e1af805f0c4618942f485ed0cbe17ac41182070646077461081d30025208e1af82fb06450776103832303ba3082318c3d306de31e42118e1d1045077e02f85d90b4616440468171003203dc0808bdd060a081c09a8c210c460bfc2f4865f0645010e5fb805f031e02e407785d90b46164425a8e2f095e303c0468171122a006401580f70202) (ReplayFast.packedGroup 6 0x184c31980bf0422397273ec28b04d939ae0438e630b2e167c28882a10bb6161c6fd8e6b129e18cc31b85e90be2193c30b8e790ada31d46048c830822060c05f4e798bb22dec5488257058139ae04382a10bb230bc5fd8c33080e15b40c18b7b152202fc12b861b1cd60b02731c06100c630aa6fdc087054217646fd84070ada2dec54882570582193c2f486130c6602fc4a78e5d82c62fea6fdcc2f18ea253c208863b0bee1a141d283a906de119c63d841f099125ce0dc8270929f06fc1074033806625cc6fd8151033219445ff8b9d01be31446e4874598aa253c3a28269811609a272dce5b041937ee0038c25008600cc0c78dfb186e06fc5f38973015e0aac03082271c9608345ff8e5b8c7203f42f94db984ae2a424bcc36f08e60eaa4b9c0330116010c4b98007184a0aac03082271b7205f40ca8bff010a25e26dcc007184a010c0198dfb186e06fc0458db912e60aac03082270bb2168c2cf859706ba1b1c0728315041a034c328863717fe17c430b80bf03063154211841f0a22313462784ff0a6239460b18a8e9bf7022c2ec85a30b2e09b4145835d062a37b60a882509b731764042808717fe30dc4b78981805609c24bcc0bf0c2e17c431b80610bb2083470181b904e230da019c5d90066254a4acc47f09911bee0a88be68067001c021818f006631446128e35104230dc0df82ab044e018410686370be2185c2d185970df6256418a4973881a10444b0cc4f083a31324accbb90106372462a8413017e035c0a88b9c929f10543a2c4af189d1bee4ac865117fe060c6e48c548067309471a8821186e06fc155822700c2083431b85f10c2e2ee404180db080e02fc0be89590ca22ffc0c1803318a919460468db8806701840418407055618dc2f8861701b602fc0be863b0bee1a1431a85ed0d1600cc20f8423189e313429880ef86de0f52019c40700c2131426484cd08ce11fc6298c4d077e13fc1d44007808617640198e350df637b4003817d06b20d74186821901de399c73140ef86be05f405782a7010e089c03480ef04ee1d1415e864f0ca217a42f6863d0c1a253c6e480f31246034c6f38173082a0254001803d04be14c45eb494f8bb6161c3a8856d0482091c7288c1c8ea325cc4a7897881df05f46fd8bae800f010c6f682a7010e1bec11380331c6a208403485d9031e0d641ae835f061a08640778007175e1d4413a8bb3047e2e3c73b840708262f046e48bc68ea32ebc02f82a7010e16842cb87451cba2f046e480f3178e034c20a8417177e2ef4245853108e62582003c35f04ee001c1ff840708261d1406980f3036a131464147458ea21d1c2a9874481df0a9c043822717722f9c0778dc918a2101c72d82471739253e2a9898081df2f9c1538087044e31542098e5b173a08fc4a78c1512de379c0b980f701de2f4a72dc05f006a035c72d494f844e08fc0ab894e800f021c13b80d9000d397e20e8c769bdb1bec0198e351042010c61b8bb71cbe036404182a1044e17640c78ded06b20d741af830d17ca001c73b827b173608fc6094e5f806638d441085d902fa0d641ae830d1cbd1bee0198e351042010c2ec86fb186e2edc150808301b2063c1ac835d061a2f944678ded1cda397e7338e5e9cdb017c4904ded880e104c6208dc91889233e07b80fd0e9a2ff237dcded00860a9c04380331c6a208403485db0bb2063c1ac835d061a1bec5d78e6d04ea2ecc73c8587178215b473d8b8f0476242412b88ce9cf703ac7344e799b922f1c20981871cee2e3c0248dca9cef017c06e823b017e184c30b85e90be21804313800180e2000409a4e6d80be0d7c15380871bf639745e080f31cee08ec7368b8e9cef1c7c44d80d30a6210545df4e6d846a2ecc6eac0491ba9397607084071cd90b0e16180be9bf705fc7338bb08df70d7c153808700d2176c13b80d90df639bc38f889b114239742a684b7113a2fd46fd85869cdf01a472a823501d62f84734c04900fd397644d88a10e36155c4bd46fb81b209dc1af808700d2017c72e816102fe39dc11d86fb01e603ac737840717491bee06c8277054e021c73480d3034e1bea734c0fd02fe017c1ff89209cbb03640348e671cee08ec72e8b9517f203ac0248e689cef0d7c2ed871f113622842a68557113a001c2c38dfb1245394606c803f1ca2025415e8e758c1a39ce37286509bdb010c01980690bb22ee40c7835906ba0c346f68be700be0a9c0438dc918a2036c2038e6717fe398c738c0fd124137b65f382a7010e31542098ded17fe399e0d38de69bdb061c02f80fd1bda061c0ee4ded8c4e17c430b80bf095e035406d8c4f18a2024420a80d28067063c01949218c4602fa341c6d50c4d189631386d50c2d188e30c85f39bda04d2019c0e500660704027808b03be01a402185d906b20d74069835f061a0ffc725862504e6247c3118227043e13f47338e69124230dc5f382a700be03f4286807f189a2e7409a86270c5217c42f986170d0602fc06f806f18a20e9420a836f189d2486113806900fe395411d805f07fe2484737c2a111162e94736c0bf0ada0b0e30d82c31cd717dc32a4e69844e2ffc11d807f1729399e1138e6300fe39540bf8e6584762e5272ac23b1725188e2ed85d90c46397c73189231b92107c2c38e5502fe2fc45f7856d0a62058c54b4e559812301c2b685310482))) (q (q (ReplayFast.packedGroup 6 0x30a413b8041058239d404c455b8bb22a7c12b816308fb25b4160425f800e00cc2aa804308fa097a2aac0e101b230bc1348bb484bf010c003841d1856104473180330542089c2aa82c10c9e17a412f4555883a30ac2ed827504ee30445da824d04d22e642c38c2f07822bf223ec56d0a9e30bc1348e35176a09dc4be43ef8086001c0cc865104b603a41ea894b123e00cc113855b008613fc0df806100660a841138c7307de25c402184ff0066089c2ec85550a96154c23e82691c6a2ef449d80d912bd11f601982270bb617642c38c75153e03844af43ef808613fc01982a1044e176c2ec827504ee30645de824d04d2161c63a888b080e15b41f7855304ae2a7a1f7c0610bb22a5c0b1895887ab2fec60384ff083a3012074c94b0332194448f825b09fa00cc11380070086176c2068531095a2fec03084ff180a1a2c606863504ea09dc5fc8bb1049a013c5ca80dd01d20f542c38b89096a2d645b5847d09a50f5603384171b9a0ecc1db8c0306d211f401d8c0b07aa0f2434780750bf21822074c08b04e615ac2b6854f056e302457080e9082e0fbc2244635837e018431a463d82a22e52130c1511731097e309863d04be09840de8163182202fc12680dd17312dee6db86a692ef31d43458c8292eb2ef43458bc68c6b0a8411389708bdb18fc2f686351c0525c612f863f0bda18d41064959817e185c2f8c5f10c6e380a4a5c1990ca2096c021800718462ff427f8c3d083a1a2c49bcc3f100312bc622436d809e029212dc1990ca2010c01982a1044e001c12d841d0d160db435e8c23188a2ff461f841303321a2c62281830112018440080bf01ba20360a88b9a900301843a8c6170be218dc10846bd82a23a0a1b6c19904b61a2c328804300660a84113800706da156c298875117f61af46194751810e01840df894f04be18d4372863e8d7b010c00382270066096c257855a8abb105c069455b810e0664345841d0ca2301c6168c7f030606fc209895501ba15460a88ba286db021c345841d0ca20a84113827304ea09dc2a8856d05720db46038c2d18fe060c030894f082638aa1b6c227081a14c41b6855b00c21d422adc227081a14c41b680870ab617c431b89368ab7185c35e80bf096e15721f7c1ad01490db60438bc7183e30cc641808b009e018407480a9129e0fbc31a8c6f0bda0db473045518d16194415082270aa21034298855b0d7a17c431b8801186601844a74801844e203428d8801126d20364068937929e1d462578bfa8aa309dc13980870d16107432882a1177e301c6168c7f00c2253c20981830c6a18dc2f685f10c5a185c35e80bf0ab6038412b855118f51a2e21189588aa310743288c0701d2105c4ac8c7f0306059407d817917ad096e0cc8651008600cc1508227000e176c2ec859f0b2e1444742894b0116096c13982750aa21d442c380e904d21a2c298825718e6306c53f804f049a02a45d183ef077a31a2345ce8f1cc6156c35e85f10c6e253c5fd84ad185915460438e630542089c2b68a950572095c5bf89370aa209a434580bf02c612dc6e48c0c8d17021c73186150c2e17b42f8868b0c6e253c61580ef185924de0438e63185e31d4604894f08223a3431b47518bb236e45bd425b92963a1404380071cc6165c2cf85110332194402180330542089c2ed825b17f606fc4a786330c6a17a42f6864f0c7e097c2988c0704d2161c60480e10ada39e212dc5db1d0a094c12d8293010e001c73185970b3e14440218033044e1d442c389370ada2a546178c75037e1044126888b12bf058c4aa4937854217645bd8a91170605442ab888b1cb91d462ed8e8504a6096c149894b010e001c731804300660a8411382691d1e12b461681bf129e18d42f6863f04ba089c1268163174603744aa425b92963a1404380070b2e167c28881990ca200cc11380430bb6176449b897112ee1d4412d85310aae161c1348c2d180e058c4aa80dd02a237724a5c0330086257c4a584070826104463a8dc918ed257e06e80d912bd252e71a8e85000e165c2cf85110332194401982270086176c4a585871cd61d4413b8bbd17820f044afc151171d1d464b889770a9a1d424a5ce630332194415085a10b2e16446e48e8904ee25dc4a581530bae12044ba895f096a123c6434e89810e2ed45d88bc71d12253a742c0071cc6010c01982a1044e05447418c23187a2e6c20880dd1d0a2edc74883c302a6310a745c6130dc6182a742ce8b02a2001c7418b9b187a022c74283c1077a310461d80e907de01440544e8b806605440038e83173603740218c3d0822308c73182a1044e38d40458e8507823a2c6204e838bb2023c1368e831c693a56045804501492a562ec8a950a9a2a3a749c045008e05ea748c0350bee01d41078601002217a433e83a484d310541344e8f881a10446394e8d8be2058c7434c4b8d0e02fc2fc861c8bef18cc31d85e90bee18043428c4a9d0b001c741808b1cc6165c2cf85110332194402180330542089c6118c3d1736104406e8e851d1703a40cc865117fa247c03380d3083208446228e898c6e060c2f88e878c2e02fa742c5db0b0e3a02741c08b0bb209b414582509d03222c15085d9123e2ff461e8c41173610442b68a9102c639fe05f86130c2e17a42f886010d02312e62580749cbb066432885d906b20d7c162864f0bd2) (ReplayFast.packedGroup 6 0x86454740ef8b46165c2ec80ef1bae044419885ed0c3e0ccc0ca8359062a0b5410c8a97151e158c38d45ed84e6208408885d901de1e643ca8bfd048a2fec15181bf0bda098a334c5a30b2e176418a89fe86630444077833104e617643cd826d17fa168c2cb89ff16d608f418842e78b46165c2ec8b5913fd0446077811105ce0cc630f85a30b2e176418989fe85cf03bc08885d918022ffc1b3813b86c229f2088c273104204445fe8bff04ea09dc5fc8bb1009e00cc2d185970bb204ec1ab835915fa09560cc8314827717643cd8982822317643cd871c81df09cc2d1859702222084077861f066612dc18a82450dd230dc13c8241182903be139811110422ff40778275027321e45ff40ef84e604444108bfd04aa17645fc813903320d741ac830d17f60184701863b0d461a341b282731042247c5fe86c700662ffc13b8bb10116039406983ff0842109460380ef180904e62d185970bb2063c1ae8241062904461988c010c3e2fa402f8273122a30e412a88a1184e380c31d86a30c560b9c088896f02fa065c63184b5027504461988c010c3e2fa402f8273122a30e412a88a1184e380c31d86a30c560b9c08886690cf21bd407b81350272061c2df85e4914309cc48a8c39048a312413b88a095c331742068c64922b023448a48a18316392c5dd43338bb206541ae433191420cfc2d185970bb20ccc1a08ae1011a187c198433391420cfc173861f15c10446088833f11420ccc1728ae10c3e02342c885a30b2e1764189899316ff0c140c5810102e12b8613985d9103a2ff2450c33f11422b841a08b6b04962dac2d1859706ce284c120831096d709cc2c885a30b2e2fe413a827917fe2ec41818b5913260bfc0bc8bcc95c30cfc5398ae117f209d45ff85a30b2e2d66122831095c30cfc2d18597062208f45ff836706c22b824a9c18b034e05b2450c61f067e0b9c1a0861f011a168c2cb85d906630c4c509818b02da06b452d42e78b46165c1898a7282230cbc19882e705ca095408848938c3e0c4a088c1111126223c5ca80eb04e621e45ff827717623a542ec818f1c99224e1398c01173e19445dd80e302ea3a52328c27904ee305c1248c488223224c600818b1c962eec06b81108c3f064c3284111913a017403886010c061b8c37286330c3e380c6138111177609e413b8c17047a3122088c17702222f520bbc08d0bb205da44ec08d0bb200d401b8bbb17aa05de080817702dd224e2ec888f112622560c7835891270d941398bff04ee09d45d88bf9009e022c4c1488f8bb2023438ec1951c9a05b238dc54f00851ba60ca8e4b177112de0ca86510b46165c2ec835d062a392c120825a82f303940bc42c3883615e42b242678dd61ba470a426190420abc2d1859f0b2e176c2ec85f304c2010c00382a105862284447889b0e3a1c6c133854d0aae144444e841d0b0e12dc4498891032a194418a888c9127058c23e80dd1bb922465fe8531180d12de36385910b4203ac03f80470096118c44942c3855e098400385f30d8e08bc11a823b182239ec5cc42618b46165c2ec818f06ba0b0c18a84b7045e08ec130480f845e30b23a4c22f17f51c7e6e78b948c0b08bc61944b79042063c2cb85a30bb20d7416183150ca2247c302835906be17cc36388a1111e1c7c38d84b701a606ac40744b787fe108420d8427096e25ec0708748896f058c25b8c0c858717640c7835d0be61b1c41085970b420c3428585630ad2087c2b583ff084a106c213802b0382122c3a6891f12460b0c4508895113212d463b83a111210b0e2ec835d061a0abc1ac835f1cde394c02f823518262ecc60e829b01b60b0a2f9c5d912a6208403182af00661b1c2d185970bb20c540cc835906be17cc467c425111714242b445f38ca218142f980e10d2e108420d84270e93302464184af18f51a5e2b4851b0ac9195620d80d28c0b0a6c14e8c228be719440a88227057a194c36a86370c0a398c48f85f30422380c10684fd173630f4001856300ea15e41e08c408be70af432a86a30d2e398c5fd8c2b173217cc2b5856507fe109c4bd8183186517ce2f98c2f01e615e420d874901a517ce20182c7878210da15fc4270989018e1578033044e176457e835f031e0d7410c830d0ac615a42b58579084a109c12082471116018c16386530daa17bc31385f305360afa2f9c05f188a30f446781871cad0afe02f8569084e109421080870be6248c0c3874d18ee2eac60f8c7f01ee06f401c836f0025018e4458be505360afc5f88bed0ca62f845c983c100c61b5401c860500e92bf62ec83570432388a4b8c23718211af6080874c8be7158c2b4856b07fe0b0a2acc5f300c2186431c80bf0ab2084a12dc6bd04b62eda4b6cc3f083a30f24aac08f0bb209c40dc895492bf06fc27f821292b31b5431b494b826a2f9249dc0dd01b22e3a35ec27b04ee304a347c6d50c09199603082311c9118d62988c2c8c13017c2fcc0bf0c4a04f22f4c46708e61324619455b81c202fa2aac6eb0cc90fbe1b983fc87cb024420e83dd177a0f9463a425f837e01844b8425b84ea2eca019c033000e03a62ec85a30b2e063c18a835c8067001c35e8032808330b427f8c728067096c0cc8651008600cc1508227000e176c48f894b01d20f541f78c2d083a398c61584110aaa097c2a585530ab6161c1348dc7176a)) (q (ReplayFast.packedGroup 6 0x8262d18597026630746148dcf067e0c641198dd7041222cc06b8191055205f402e893118aa2f1c143874d1c663112498c0fd05520344064805d0bb227e419589730422083427e81b9037615a413889311826311c5db85df06da067c50b497382fa18ec31b86a30daa18ac336813d096a0d32459c233055205f40004209983a30a46e781330b46165c19f83190466375c154805d01ba385410481911916021415485d912e631141958a0313fe3734459497382fa034406485d904e209b4017827307c225ec2068c7e84130174154823301ba38546eb8085031605f406489f90412177c20989728413176410488ef04e609b270ac0d10ad2159427e856b1bbb37741084dd78552062c0be80d1019231a412f86330c6e1b8c36a864f0cda0d342ef8c0f0aca15ac60c8bff01ba0b126e7cc1d0466062c6e78c01183a04cc2d185971bad37766f782c4985304cc0c58c291bba03a46004ddd983a08cc0998c29183a168c2cb8dcf1baf0c646eb46cd8dce1b342c64dd7971205f402e8e5b01a203242ed85d9053a0a8c1558c4918723194138826d050e1594017857d059a0f841fc88b89b9f04cc0744c298266168c2cb833f063230a26e6c17d01a23734108863b0d46186c05f85570d2e322a6e6c0d109fa154c2b48c8a8c230254308863a9b730d044594c6983223032614c9f90682067442549f98bb2068c4fc4c1d8266062c06880c90b46165c2ec85a117f603a40c88319184e30cc2578c2d083a0f84615848b005e11cc1388c23065627da60cc0d11141305602e822d007201c25e7c32b06952f3672c8078971303242ec81b9037e1b1a5bfc4fd0ad12dae623878318412d66152829b18912bf60688409081a31dc6458a718a1e15a20bbc035006e2ed40bb8bce949f0ab46234a1388e62a324f4c3bd0749273e27e821e93270d7c170498381a202e628585688003017400086a30c76083400680030171000602e86070c5600024bec413129925ce05f834d0c32258e35f866e92a70a1c5d749438816103c5f7841d17d917b62f68a7c8c8b186c12e86a30c8915ee2bd85629263176460a80ad186d23be4778c0e8f07070c3c148f98d020e8a477c32b188d230e2bd82e0850f022c2ec828704d922862bd8564911f3a2c05f4799986e0cac6244795811e077a3c1c5d9011e0a14137478180ba035c04a80730e9f1a3c307474d81fa04d23a3c08704b9018e09d86bd00c6187c2d185970316392c71e831280c71d343a386bd0c3e04ec03185a30b2e0c4c43c823b18291d3635e808d00c6089c09d85910b4617643a7874d16fe07fa3a6c61f0b46165c01581c10e9a0c623a7c08d0bb200640c581708e8f08e403147398bb6176413882968e3706541ac46bd8e362ffc35e8bcd00c6055c732404780ca011c38ec0ed00fd1c6e43c813b0b46165c18986bd02962f32308c6a30c211bd6073828d05b11af609d80630d7a0c7c38d86f486db022c073828d06d91c6e2d1859702ba054c5ca8313047604e237ac10f0b22165c2d0845f0bae2cf235ec10f0b46164418285a10d7a117c4e046bd8d7a279c4f485b70276168c2cb848d0dea303426684bf02860c4c19f88191c291bd625a89d70932273a35ec9e90b22165c2eb849b0946273c25f84b5181917d62c885a3060917ce32280130d4617d2181c3c105cf02fc4b18072827704ec2f685f3034e21120adc57d0ac904ee09d878100c6089c2c885a30b2e17642d082e713260c0c18286bd0bfe2fec1198b9506ba056c0a6819b181612145ef8c0d08d6293a173c063063e29c42c8859705cd04ee3c1813b142617644a98c008db7063c43c85910b461af43a68e4b060a00ac00c8e3503fd1a76373869c8277018c2ec835f06ae16442cb832114e229cc2eb849b0946293c25f84b518c5018e03188c3027604cc2d185970626176437a818b0db60d6237ac063121a176446686db11be0d0444a8c008db7018c0d988f886631b7436d413b80c616442d18597027622c418283311186052c189433180c604ec45885a30b220c14087814b01dd05b6600861f17d104ee17d85d900c62334486873902762f7c0c58e4b02e205b4015801902022f2c17f8be103fe069c46f83411c7a2fa209dc0630b2216840a9814b08be23ba077cbdf0d7a2f2a031c0ef0222018c198813a8dd3176413843318662187c2ec818b02e2392c01582710b46165c2ed8295062624c2363c271187119a618985ed86be17642f689fe8be717642f946538ada2a5a09dc063022203bc329813b17f5194e60083310bb2077c329893912fa0d041b389428ca7176c12082928be717b453e413b8222018c105836702750cc62ed808f01160a543a3413b82222ffc0318c010bb204ec0318c010b46165c18885ec84bf01842ec8e03041a25cc5fe40638bb2225408880ef111e2ffc0318bfb053a01842f98e35011600cc2ec835f0d8e03940c780d30842106c6038c090112038412f82bd17fa194c13886d503721d3a031c5f31c6a022c0ef8062822303bc43c81110b46165c1988c010cd20b245ac85ec8d1b086418846698b46165c5ac89308bdb29cc1a08a128663187c04685d912a6168c2cb83131426168c2cb8313049616442d185970606264c18e8a7105cf175c2508a408223176449c82cd05920b9c2ec8a971bae0d5c1ac80d10332159402186690a9e) (ReplayFast.packedGroup 6 0x6fc1d28075139e30b253ec02301a5250e13a82608e8b1104069468f8bb219a60478271005e10841f0457d80ba176461f8c7b011e077c06f8271078230b40e182a9183605f605f822d0072185c3478074816303440c5817d01ba035c06f80b117fe2ec4604826902b6394a104c467026d02c60be80d701be034405883e50322063c0c680dd04121e542cb85d90b42293c4598745065615f4719866918fe177c4a1848518fa11ac5464943816203440be80dd01ae037c1f2866918f6313c06284d10c3519a6058819101a208240be80dd01ae037c2be8e330f2a22cc0c78a4f065606342d185970bb214c40d0866914f915f62b28a710afa31d20cfcc8b08e62fda058cdcd0b4206442cb818d073e122c0c7817d01be035c06e82090f2a17cc3a28afd0656250c0cf84af016231524a1c23d081e1bd65e382691905103e2ec8942847b2f241348c84833f320463f85df1cb502c6104879502fa035c06f81910be6063c57e832b031a1d1407e8dcd0162062c48f836f095e322c5e38531081e307c11e836d033e1bd257ecc6318be2eec2578dce8e8b27e45d7826917e117ce6228bb7188212bc1348c3e8afb15f43a28bb8881f017401c81bd0be6098a0bec20903160344207817d180a10745388e5288270014039417d881e104c0c582090f2a247c0be80d100ba06340c78191149e2f844598afd065602fc30a86190dca1afc316866f1b9a316420e89f901fa05924fcc9f917e938ce64584af0e9531663ca88b3065631e47358c7697c32f8415282a718b629c46324be18f2a30e461e8a71142517be36a85ee9797284c5f04afd81a22f2c4be8c7715fa38ca5e5c56514e215f463b840518e9293e62d8c63083a2f2a459c80112d9103e0c582090f2a247c0be805d1b9a103c4598c0f17fa397c15380be916722cc0c78a4f12992f8661c82a718c9293e5278bcb895e3172527c18b04121e5448f840f02fa01744598dcd18ca30e415380bf01a2033406483e11c9a0dcc62c48b3881e3734209818b04121e5448f817d019a017419f8a13017e185430b86e50daa18b431f86811166397c0c68191149e0594732800d01f603f412e8bcb04e639840bc8be104f22eba527c191031a08243ca80d1019201741958a4f18822f946228c3f078211cc1f08369074539ae2ef834e9ccb16842cb839f091617646238be512863112730c5a30b2e08f418985fe9cbf103c6e682090316034406680c91ca60f8472683731805264e1e08072916708243ca8dcd1166394c4c98a4f187d264e6e688b31ca60cac0c582090f2a247c207817d00ba284c05f86190d7e19bc20980c5048a1e54509858513260d2a72ec2d906be0d2a72dc5a10966165c1cf848b0bb22a34257847317dd394e1048795031631c60318beb9122303a527c1911001284e1528a4e9167103c6e6818b04121e5448f817d01a20334064805d079e0f741f083e31166311c61d82ad1c9a02fa459c02f081e37340c582090f2a247c0be80cd00ba0a9405f88b31c9a31c460185df06560634259839f0b2e17642d0848b14262faa726c6170daa1a0430986e30c020da4017805d00760ef403a83a5139f089c4e748b3831608243ca891f081e05f402e82a5017e185c36a86810c261b8c30080cd032231bc459803b077a13f403a8227043d38f6601803b077a01ca207cdcd0822103c0c88c8a9307119c07e8136929b06440c78c6288270824209894d1892260c003494d8826062c5ff894d189a10742568c4e92e70a94195801107a6098a4a6c18b08262ffc1048795186e0cac4c18c57073e165c2ec85a1031a06445f3848b18aa250e23985df1519104e1048983082523be02e8e7e8827062c1048795123e001c6148973128608243ca8007185223bc4a6840d082525360c88209000e1e54614894311de062c48f817d00ba02fc30c86bf0cde25342ef8c69179e31124a6c18b04121e5448f8007185205f402e80bf0c321afc3378943069923be0c582090f2a247c0be805d11de0644645894d1c5702fc30c86bf0cde0d2a4a1c18b0412001c3ca8c2906c238aa459c0d10192017463f841d07c231dc1b483731165104e20984110322250a719c41d18fd38ae3ca891f12e706446008c63031a2fa407e84af02fa25cc62e841d18b6388e23986089c2b3a3c63c84091901375e189821c9b9f09a462e4dcd93060822614cb59053e30e2104c18d0411307648f8bfd037e24c2609c509189927a660c8bfe92e7102c2078c5d083a316a4a9c95305560ab46134953986a0aa463249439cbe31fa459c9e918dd186e2c2844884130644104818b02fa032402e85d917be2f8c5fa80851166250c30d8be504e200bc0e18be1045a25cc5fb82ab182624c406e80d712a62f9a609c0d1019a13f427f83b317d925ce104818b17be06445fa80c901a2176430d8be504e22f8c0e18be1045a250c459808502fa01742b4856509fa307449882a912e524c6715820e8c3708240c88bf512862f8c459818b17be02140be80d100ba0a8c4988bf70ad2159427e8c13041e18ec351861b017e307606e80df17ce15f45f84c13846230645f3493184122f8c151819117ea250c0c58bdf126227e62578bee92e703a45f4493191660344064805d083a0f845f6836906e613fc5f583bd074a1a14351863b0466083a459c0c90bb206e40df827117c9)))) (q (q (ReplayFast.packedGroup 6 0x142463a46f5873e102420186f51c29003e0ef82a50302004404280b100ba02fc30b86d50c4e003c2568c730d16108c4c18bee82fb0604042817c8957108c2138c78801f077c15280850302017405f86170daa1a0430a86e50656004405884ad0956132426284670cde003c1d1466f87860f0463e84cb18f5003e3168085001e0592255c1df054a02140c0805d017e1854372863f095612b44b980690c2e1b5434086130dc61a44300832b0022106463d83c1139e0974139866f189e10ce2b684328cdf031c042818100ba02fc30c86bf0cde091472e497389560e7c0ef82a5010a060402e84ad185a01040df8233126112ae00889730956320457ec427017125ce4b981df054a02140c0805d017e185c36a8637095630b462782311c0525ce00884ab069e3202255c1df054a02140c0805d017e185c36a86810c2a1b9431f86130dc61a4400889731cd602c402e834d0992131423383a307560f0c27e8569190a132c644434d8832109c64241df8302004404285d903be024420f83e1005e0d3413884aa8e8b1d3c04c44ab81620f3c4b684110806311c3a28c40869b107c04883e1005e176413880b1083e02441f0837306d20f3c02e896d187612ac1de867d0d021b8c36a86910c2e10c405f8c410e8a284a0efc01103be0d34203840d0827372463d434d83be0ab40c08011010a02c402e80bf0c26185c30c86e30daa1afc34886810c4e19bc2098795187e0d3461e868b0846260c5f2434d8f2a0dbc2558419069a310461b82c78ada0b1a255c0b100ba1324262846707460f0c1e084aa869b1e5415680c7083231041e08e4d048a10dc2b5854f05c20d7c1a6441383be0ab40428181002202c42098a9f15fa12b4639868b084630845f749839306132257ec2ad010a060402e80bf0c2e1b5431b86130dc618041cf8237185a01046278231041e000c0384237810a017405f8afd046e30925d9cc31099630ba11bc08f0c261b8c300805d0bb209c40e18c11007208dc0384afd86de023c02e80bf0c2e1b5434080b10bb213fc72683ab08ce132420c827118a206e457e4a9f811e021402e80bf002202c42ec8783050e09b41388273004206e454f8bb318df108c5dec0f101a52ece30986e30c1602147328bbc953f021402e80bf0c261b8c3058a9f00722dfc04a8bb496ff017427f822d12612a7e30986e30c1602147328bb288270ab4042818100ba02fc30b86d50d0202c461f8c23082630f4345842318422f92209c0b100ba0dbc27f83ab1c9a119c62084190991077e0088413190238e4623808f03be30d419f895303020214058805d017e184c3718601153e315c1188b7f18f21a2c2118bf71843132407e84670c112dfe0588b7f07860f046448c850832132c2624b7f811e01742ec8075006a00e45e48e7d18412a7e30986e30c02311c04781df186a30545b54413884e02e4213834f0afa104c541c88b119523be11880009197232c6398401058631d2465c40908061bd61618c7a8afb0a7c1548c2488270d3c2138181010a017405f86170daa1a0431b84130be62dfc2be45f3884e222a2bec05d0bb230ac61e8c4d011e09c411881b9041d104e05884270992119c02e841306de2dfc1d544ab9882132c6214413858615f21a7c427114105f607e86088023167c2cb85d91cc212ac6458e5b083a31dc0be834f0022318c209816310f2315400380330c0a30cc28884ff1195104e64582a708220214058805d0bb202fc30b86d50c4e104c619835d061a1d345fa4413854e1044042805d037e21e427f8e85126100461a7808503020cac008434f81ae037c37a401199160a9c6e3841d18ee104402e80bf0c26185c37186d50c1618043408413069e3154008836b190609a473c8bc686d7176c2ec842b0ada161c54f8553152d004602e80bf0c2e1b5434086150dca18fc47783a5044e08dc008836b183e097463781c109f2015c1398202869f10746e38c8b18ee1044153805d017e184c37186010c2e1b54340841300d2186435f866f0c2a1b9431f8691016229f464185f31ca613f4122821f0372098c2a9834e8be70a9c0088263150615342194413991631dc208805d186613fc20983a482fb39842558c8b1cb6107463b84110122021462281df18660aac27f85f31cf6318c0c0817c8be717cc72d417d8122077c6198dc7083a31dc0be88ef1d0b08c462a4dc7883a31dc1de83c118de371c641417d883a31dc04880b102fa29f41e08c829d0730cc645859f0b2e176463b8e7f8a222a3e27f8a8e9cf702c402e85d9011e077c4108c3304e20d6413982ab0372070c1af8c1f045a083431986e30c9e0af443c8c549cf309dc7324aff8a962bfa53ec09114f939d61b98e6f81ce0ff253ec41501ea29f41f04e6b878210c2632c04318c92a0e2ec8a828be7024405885d901aa037406b80df0be609c401080d3082a31441438bc09ccb00d404c4e61816212ac72d8091083a10841f08c7706d20dcc63783bd1cbe320c3a2c09108420f8401187450ac9397e20180df0aca15a42b584fd086637447294e5b895612b463f4def84620b146f78e029c9b100402e836f1c99394e02e8e4d87820e920bec05d0bb2077c1388c3303860aa40be8c1e9b9f037406b8bb89b9b1a442194c59837e2bf61188930951b02441f080230e8b02443a283dc939f01740dc80110006) (q (ReplayFast.packedGroup 6 0x1400880b103a61324233800f010a017462d868b17d203f40bf85f8846f00140e988a1046e15a42848c13053a30aa11bc00f03a6228400282c518b608dc20e840118b90b16058805d0bb20d642b2856906be15ac27e8509182630ac1188ddc846f001400880b103a61324007808500ba309c62d8c4904621a2c23c8be918c205fc1e58bcc800b00440e9800f046e0dac00280b9000e0f92002c36b046e074c0078011010a01740028c6508221e6c21886810daa185c05f81631b92165c1cf859f0a22176c617858709fe190a002c36b046e004405881d3098a0ea40028409058a0ef4337809107c20dcc2b28a8d18d50b160e9823706d6004405884c908ce003c1d480b100ba17642b285690ad613f42bc8c5f185e314421b835904620e9c1af82c4875315942bc8c2f053a3142002c36b046e004405881d30992119c262800f00ba176400283c307520d642b2856906be15ac27e8579086e30bc62883ab04620b1634382c50ce2195a21bc36906de233463d43a998be132c630400586d608dc00880b103a61324233808500ba0ea405f86130c2e1b8c36a86010d020e8c1b4800506de233403a8c4f046230b21d4c01102c60ea42ab43e59b92317a1d4c5d90aca1a5c2bc88c9046230ba1b5c237002202c40e984c908ce003c042805d08060f041f287950c6231940038c3918920a9c2b684370d2a1a6436a86710d0218741d480bf02c60daa1f2c3c1080608dc00880b103a61324233800f010a017437a8c6508621a4c0b183e5017d1a4e2cb839f0b3e144434987968deb0f0402e8630846f0044007823d0162074c209800f0dea01740e980110162132423383c1080608da318c4030aca15a42b584fd0c6108f66e4823c8f3710441cf80b10992119c262805d0f360da41b788cd008219bc1d448cd81220f823cdc4110162132423384c500ba0e8c1d583c309fe2eca3cbc411152a18c61d48dd1086d0f962088630846f0dbc6e941d3801e00442cf85970bb61064211842718ca08dc62d81d307ca31342c38007006615b46158511046210ce48289090aa624421f2c00f0022108c11b887918b508de0078011084e319421184190b3e165c2ed823718be0f946288587000e00cc617851109fe08c448189050a9a241a1f2c00f0022106411b823d90f2317a11bc00f0022109c20f823d046e001c2568c5c846f004421384190bb608f42c3800f18ca08dc15383c1083e108c1ff808502c201742cf85970bb21444219853107ca02fc0b186431536153c54b4433816201746278c2d008208c46fd43e58c2e1b5434086130dc61a441e08e4d09fe10cc612423d801e004420f86f507ca003c008842718ca08dc1e0823c87cb004420f800f07ca1bd643c8c5c87cb0ffc042800f0022109c6328237054e01740b180bf0c2e1b5434086130dc61a441e08e4d086e153c57f423d8bb214c454042378022109c007823d046e1e540038c38846f004421384190bb608f42c383c1001e319420f842307fe032c0b0859f0b2e176428883e504da09cc11b81630c861a4e27f836b1849190e2ec8a95152108de218808500ba08dc6278c2d046215b423e443185420aac61243e580ba01b461b8c23046213fc740423d801e08f43ca83e4847b003c008842718ca107c21184190b3e165c288823d0c8610c400788791775190e2ed809307f217645438a890aa62a1211ec00f07fe02140b1806f047a10c614383e590f230e211ec00f0022109c63283ff176e2ed41558a9e80df00d404b860d0dca1a4c735400f802202c400780d501ba035c06f855708620cac321808b00de074c33d83e51b9208f21f4c53113fd08f60e9833f0966168c2cb85d918f625dc18c88a113fe14c464241d38832108c63a406f8022003c06b80df0c86022c06e855708620cac06a80b10b3e165c2ec839f00de131433d88a103a608f4288826907ba30bc1f484cd09fe10fc53f467b80d2034a037c011083e01ba321cdc91781074e4508dc918f6321429881d28aaf372462844319b92098e5e082871881077e6238287179101be00780df01ae037400885d90832109c1a68c7b18a22f041438c41065614c40e98a8101ba037c62885d900de091446641d3873e167c2cb85d91cfe30ba007c011001e0f3c20e841f04c6074c0ef8983070f101c05c874a83bf0244008841f07c20dcc20e8c6706d230ac0ef88a1189a260c118803b00ba0f1c03a86030dca19ec1c341df883a0f3c3a584071305074e1318011001e107c0ef84110806074c05c8091083e0f841b988a11b9210c221fc3c3077a31b2218c2a500ba30bc6288c6b046200ec1de80750c021b8c3198e0283a7074c0084263802202c4007841f098a1324233809107c20dcc1b4841d03be0a940c0808500ba02fc30986170dc61b5430586910d02098c633803b0826313421883e504ee0262218c3c70861104e04883e106e6008c1ee85db14fa39bc069426380ba39ac1d183c3077a31b42658c6a801f077c195818100220214058805d001e0ffc26484670dea10fc639868b17de03f409b86290d7e190c1318a711902101c209426397de0ffc152833f0b46165c2ec8c2d063206fc1318a030002155c1188c811142313a21fc01103be003c37a80b107fe131419585d9081a10041e88a870f2e1e6c4b98c85087e034a4c1cdc918e925ce2b28569087a) (ReplayFast.packedGroup 6 0x26023cdc5970b3e0e7c2888005016230246078bfb181a10dc07a85df09fe023c40480d28ea3003c002867112a60914058869901be0e7c70a8005181e2fec60384ff0c691a662ec8750886f001463842458d3210dc067800f0f2a11e430f85d9019602c40b8802b0b46165c1224479800a018c0588c09181e29f44484437800a1a641a686710196003c03180b10bb2254c3cd8437120a187c0b8802b01ee09c423c85311212107453e8c749213273c209841718e52416604841718090d36065800500c602c42ec8419069a107c6048c7b02e214c4015827118811e6e2cb800f0b3e0e7c2888699000a02c42d0879b14fa32146048c2f190613fc30f85df17e2122c2398b568f370014338800f12a6032c03180b10b46165c2ec879b0c3e05c418c802b01ee09c44e780d7120a26042988e4b177d24162cb859f073e1444622897312111e6e1ff80cb000a018c2ec8c0f17f6301c44880890f060a1c1388bf9176206e406b8b7e8d330ffc06780cb001e0014058805d0bb2037c3cd86990ce22a043ca8a13120a187c0b8802b01ee1e5c53f842b0a1a10a2540c0050f361a64338800f12a62a0234cc0cf0196001403180b1095631bc20f86990a6231ca540c0df07fe032c058805d0bb2241430f8171005603dc13889cf14ff0f3c20e896d17da021c49049cf87fe0014031805d0c4a021c05f86170daa189c4bb8531026a2fba4bbc05d12ed18961ff80cb00ba1a4c04480bf0c4a252a482c0df07fe032c002806300ba17646028c0f083a22446038783050e09b40448bf9176209cc05f80391d1602623cdc5a30b2e003c482861f0ab2033c2ec80cb016205c40158245848a375a2acc5d9019602c40b8802b04e203dc30f800500c6168c2cb83190f36107c2ac8983830a2fdc5f7857b8a622f922acca1301be0ffc002806300ba15644b98087017e185c36a86270af6017427f8977826a2fda2acc39f0b2e167c28880df07fe032c02e8635190230b43498bef037e021c2ac479b8c3e168c2cb83190bb2032c0588171005609c407b80df07fe0014338879b12ed26067258bc892ef0014338839f0b2e167c2888a1300ba322c6228c3317ea021c27f81bf0ab31564536479b94260f0406f805d0f3625cc0438e3092e7311c27f8c228f370e7c2cb859f0a22284c06f805d1212021c3cd4909988e177c536490581be0ffc002806300ba303c15689050f2a247c448841f0ce21e6a482c005181e0ab41e080df07fe018c5fd84ff120a224420f88c8920b001402e8783050e2fe45d8822d1d2123260028c0f17f613fc1cf85970b3e144415680df07fe01743388c0d0bbe202c3cdc0bf0c261b8c3488e6a8f2f168c2cb831304490f4e1548c22801f056c2098005016217640078c0118be02340b8801f177a00140b68c01113a018c02e83ff0842109c2128c5d18c60f4c62d4751811a05c400f8bbc801f056c209800f1141104e00280b101ae037c5e08e4b1811003e00284270ce2109421083ff0196003c152808702b602c402e85d9017e185c36a86270f2e1d4460484310c3e05c42098bf08f2f0014058805d0bb2301430f817117da03dc09a4751800a02c402e85d90cae301c63f861f02e22fbc209c0f71cad098e00284270ce210841ff80cb0162176432b8c0718fe187c0b88bef01ee388a007c15b000a02c4131800f0f2a31045fe8413011a1d44078867a8ea300145fe861f17ca176404680b102e204045e8803700c601742108427084a1a4c622869907a70f4c1e0847300e61bd61d18e370c01056e20d815a8d2b001405885d9180230e4343c08d0d0d003e4508263000a032c2108427084a1a5434c86930ce20aa4007426381ae037c131400f81120ffc002805d017e185c36a86810cae3024218800f0c3e25e45f84699800a02c42ec8c050d0e30f234ac005016217645fd868718451a4e00280b10bb2301c61f8687930205c2338c18503122fd430f8c0c8caf02241e0805d0c6a02fc27e86130ac61b8c2b58dcc8c6b01740448c4b1c9918c602e8dee8c3b0ffc3478a828997017411884ca8af718d461a447d84de09cc23e45618af215822abcc5508e62f9a265c0cb0bb209c413681b904e6390a209c3ff0806101c200874b14e2104c6394437886e321420b8c7888f3310420b8c3c886f106c2128c748863109c20d8c82830706040c18c62874f142c2bd436b8ea202fa162c2d104d90a8604780d2847b02441ee4237876613f4109400380ba02fc30986e30c0201d4001893083a71764047826d05a6034a008cbbb050e30e2007c4fd0af50016008800f000a037406f83e510f2155a002c1d3054208dc00280b9000d001611b82a10f2a00140e9800f18b6312420e8a7118522b841b54237846e0044007823c85430a8400880b103a613242d185970bb238641ae42a185421524002800f18b60e9c20e8ae0854308dc002801103a6003c63288a1054237246178c51053a0b12150c00f03a600144458c5a846f001400880b103a61314264800f046e10c46328407086e001c62482a106d510de43c800f03a6004405884c9098a001411b843118ca101c5f0836a886302c42cb85d90b4229c462d835d061a0ea624c8486846f001400880b1001e08dc6328407074e21e401983a90d1603a21d4c42b0bb6161c2cf85971856313428882310ada10ca1d3c95306d7))) (q (q (ReplayFast.packedGroup 6 0xf3c002805d181e2ffc5fd83d50822037411880d5119a0dcc60183bd000617dc005820e81ab001420a841f11923022039c41d000a02c402e84210d1e2334016837312de300c5ff8c0517f6247c5fe803b077a037411880750c021b8c3098633017e253c20184fd0ac23022037c00500c603540398795086e187c4c180d500e61e5421b85d9011a02c40b880f7001e0ea430f8a1300de01740bb8bef187e021c0cf80bf07fe0e1c4be8c7b1b9231fa0cfc05d0c4505de06a80730f2a10dc2ec808d016205c407b802d001e0ea430f8a1300de01740448177041202fa0bbc00500c61e542bd805d0c2e1b5431381770a62252a0bbc6170daa189c034805d18f204dc233850d076901ce03780d5001e0014058895300e6187c6f38177030a19c45f684230c4105de00780d500de254c03983a90c3e05dc209896082ef03544a9800f00de01cc046861f075217640588171005603dc122819f02ee0826205840d1c7505de48a82730112176404680b102e203dc1d4861f00ba02fc30986170dc61b5430586010c4e25dc104821102ee02545da8071051625c2108c08900ba02fc30b86d50c6e184c371864f04e6001403182310582152c108420980ba04d45f3419f8bb20234058817101ee00b400f861f075608da039c0050162303c21b8bff180e30145fd8089081a01cc0c286710d162f7a039c23101ba023c002806300ba176405f86170daa18dc1b5820d0a9606e423e406f81aa003c0028063045a1e5421b861f0752260c21b85d9011a02c40b8810114260e7c70a805d033e01bc61f8bd7010e00dc05f86130dc6180403983c10cde0d34262406f8bb20234058817101ee187c509800500c60174044857b017e185c36a862700de0824264406f9426017404480bf0c261b8c300800500c6176404680b102e2040420c834d04c601bc2988980833f10dc2ec808d016205c407b861f073e3854002806300ba0d2404480bf0c2e1b54313857b0bd214c40cf81368bd3017472b8c448af715ec5fb434980ba30fc5f78c7f010e11cc2fc42e7989e30dc2988c56845b0e7c06a800f000a254c116861f05ce19c41ee855906990b9e00780d512a608b42ec808d016205c407b802b0b2e187c1d4839f0b4209141d280d512a6003c116808d0c3e0ea42ec80b102e200ac07b8245073e385402e8625017e185c36a862705ce03540078953045a187c31285d9011a02c40b880f707520e7c70a85e9069118962d08597073e122c2cf8511011232045f78c7f008211cc3f045e98462017440484ff06d50d266278be70aae022430442458bb209c44e7422d873e165c2cf85111c2a00142ed8c0f17fe301c5fd84ff045a19c46e485871812190c2b68349170508b627f8089000a2ffc11880dd00ba0daa06ac22d01720354116800f048a187c1d4857d0ad214246098c2b07ba11e64778bec848b00144458c0481ab08b405c822d048a187c00785a30b2e0c6406a4413985a23bc5f743dd800a02c42cb85a1074a19c21d4c0b11c96373a173cbe30bd204da06ac5d9011a02c40b8801f0056187c1cf85970b4215a42b2869701a609c427e80d50af20b9c1d2c4c907521312173c57d073e00142cb85a10ce2122c1738c4f185a2fbc63f823108e622f2173c05d0112102431a8c41185e31646284245845a0014603836f000a15942bc8c090782397a116c00f000a02c402e85d901960ffc20d8427084a104c338822d0c3e05c401580f704e20a9c1228c7317da02244904245801e176406580b1045a05c4015861f019e09142858796854f2d646148c3684c7104c02e8bd1188200dc4c942458bb2032c058800f045a05c40158271020203dc30f8005084e19c420d841307fe01742be8625010e02fc30986e30c0209142098c2f17b219946284245801e15f400284270ce2106c20985d9019602c41168171005609c430f80f70c4a021c131422d800a109c338841b082610941ff8bff180e3024602829f0cad003e0028063016201742ec800f045a30040b68c65011a05c444e802d048a021c153853118ba10741f08c5b07fe105420f841318be318c1e0818705cd091634a822d801e02c42ed8245045a1e5434c8479086e10ac04883dd07c239d433d422d848a001405885d9074a08b4048841d07c230140168170845b0e940078953048a02c434c822c846f01745fb8c47186a31e40c281bf12ee18a435f8639046d0eae2ec808d016205c407b861f000a018c02e8089081a14c45f281350c521afc30c80bf01ae0b2e7258bb6845b001403180b100ba17646028c0f17f6301c21b806b011210340478783050e09b40e98c6f17f22ec40698671181a06ec11680d70596177c498854b12210e960078953048a0014058805d0bb20e9426484670ea20f3c04883e1005e00b41b4896f181e2fec1ea841107561a14351863b04e2001402e895f17f91d4612280b1074a132423384c5073e003c4a985970b421d4430f83a88ea30e7c70a800500ba303c5fd8c07086e13fc1b7878307562fe434281bb045a1a8c31d820e874b165c007859f073e14444a98245000a02c402e86710ea20f3c04883e1005a0da41b9896f1806303c60683d5077a10442ef83a510161a0436a8617017e035c209826917611d46007824501621d4434c879a9013176404680b102e203dc30f80050ce22fdc0cf860901ae) (ReplayFast.packedGroup 6 0x14c407e806100062e7c1cf806b149e211421184c91d26119c09e86290d7e18e4701822700fd03562d185970632003c2ec832b01aa30b45f78c8100c206fc07e8a0313fe177c2a98c7f0426108c264863b08ce03be351862b027903562d1859706320e7c19585d90ed227fc257857b0a6203f464584ab0992119c09e86270daa18bc0b240bb817a018c2d18597006e0c642cf8511017631746138c5b18ca13fc2988a688177165c031859f0a2202f404b85a3006e0c642ec832b0176320402089fc817702f403180970b46165c01b831900ea035420c80ba81ab165c2d083a481770cac06a80c7019e176c2ec89f301760fe206ac0030bb20fa45d64075865612bc03a8c8a817b018c04b84ad187d02ee02280af849e01fa031c063180e0d3c2548c0c80c700dc03188cf0b46165c18c834f00da02bc05ccc5d016312bc63140af8b42165c1a7848b0bb20cac4fc80af18e631fc23989f6815f16842cb848b0bb227e42578c7713ee11b40ae8c8680db000c38f4063987e0d3c4004037806e018c036809797d61af2036c15100d901e6039842880eb14c47414073849e16141e6852880db000c2cf85970bb22e645cf8ba3175a0cac298871f0d1614445478ba080c72284001863d084e000c03184af02a22eaa031c0030aa100e60aa8480806f000c406400f801e0a941518c26801f0f4c61c400584ba06fc61684af1865000e0018879001e00140398002801f000c00280b10f2a00e40078e4b1c6a00dc13084b70db6096a01bc0050006003c00380b1007202340348de70bb20d641ae81ab01a6109c186803717ce061c62a40398006001405885d906ba0c343ca803712462bf421b4005800602e401c8091001e00dc05780bb0006001405885d917f62ffc0318bfd06b209c41af802f09960f82031c00f000a2ffc5fd82310072107460283cf006e02f405780bb0006018c02e859f0b2e01b402180330a220f544688899129e38d42fb826907823022036c037015e02ec00180b10bb210841ac856506be15ac3184039812e003c01b80af0176000c00280b100ba17645fd8bff046200e4047882104e209cc1ac81b91c5d00e61188005180e00dc05780bb000602c42ec843717fa0d641af86311c4a15ac31d85650ac61a8c20d842509fa1a146048e4d180900de0018037007201b4007807380ea001a01cc039000501b604b803700da1074001800500ba167c2cb8bfb180a2ffc118829d00e6010c0198511082213fc60e873712a901b620e809100060014058805d0b46165c2ec835d14fa0c5430f8bfb180a302411983c100f21804371863304be0a8c1558bfd0d1e303a01bc003006e00e601c8879075100de0018037016217641ac879500da399c001800517fa0a6c09c406d800600dc05885d906b201a402e80d5011a379c0b880f7001e06ac06983ff00da02fc04380890d2501b602e86130c2e1b8c36a86010c4e04d400180b10bb20d74186800500ba01b40778be71caa392206ac003006e02c42ec835d061a1e540028c07086e247c5ef800f17fe39dc1ff840914e2301201bc0030b46165c01b80390c3e0c54199403981ba000c0028138806f000c05885a30b2e176401b835d0072187c18a4039816a00145fd829d05462ffc5fe8783050e20845fc8bb104e600e43a28c148173187c0744037806e025e30f80e9000500de007800517fe301c5fd8037081610046068dc9181100de1188005180e022402e80bf12aa185c2f88bfc801f21e4001c005016201742ec800f00063004624816d011a187c0b883a9005600b407b803718ba10741f08c5b07fe108420a841f0d2a09c45e58c6518c6021c0c38209017d00de002800302da30042ec808d016205c407b800f0752018c0448037184e1e5461c82a70a6231940378097030e2bf4631409780ba067c05f406f87fe10245388c5a806f022400280031802176404680b102e204045ea800f0752227462486650c061b943068e4b012e2eea001c00f000a02c402e806f083a000c3ca82a700ea00dc05780bd0ce2107c26484c5119a0f74233836906e6187c23d8bff180a303c21f84cf0746302433e8489058d00de20e8091079e0014058805d0bb200dc3a58961180a25b406e8171010e00b41f083ff082a02fc63a86130ada1b8c3488434806f107404880b100ba165c2ec85a101aa02e46f38171075200b407b810107c20f7c1ff8415083e122c0bb8037041202fc04380830595082602e86130c2e1b8c36a86910c4e0b1c5f88e57190500de02e8c4717ba32140438037060505de002806318aa2f9c2ab8bd3186e315c62885df081e00dc04383c104ae1e044b280a3177102e600280b100ba2ffc5ef891f181e037420880bf0c26185c37186d50d221a0405c88cd06d20dcc60183bd0746119c23984c918190356002805d0c3e2ffc48f8c0f01ba104405f86130dc6180434880b9119a0dcc71e40b9800a303c2088bff01ba10547358c0880eb108405c400380de107400780050162017400180af017a19c420f84c9119a0f74233836906e6187c23d8c0317fe30145fd843f007608c437a80748007003c2be806f083a0f3c002800312c2301461580dd0c3e11e2001c00f00de15f4039841d012202c42d185970bb21684001861f02e20c6401683e10ab2105420f8bf1190a320c24585df08e62952001c57d00e6)) (q (ReplayFast.packedGroup 6 0x4403cc6170daa189c0a8874d17d10106213856b0ac90016042800f000606042be8005008237242568ba3185a313c6408c7b00c2101c07080bf0c2e1b5431381510e9a2fba009c013068228da039c0030bb22e6c5d2832b0a62194a020c005001e168c2cb8041095a313c6408c7f0bbe0c441b08a168083003c1b3403f8bb20b9c3cc85ec807301841094021811e176c2ec8dff04d90016007857d030202142ed85d9000a023c136827104e600840e1829901ca010430e80d3007e106c2128c2d189e306c63d8e63045200e2020c5db001e001404785d904da09c40e1829901ca008406885690aca01cc0c8806c807f176c0078005011e1764136827103860a64072802104e615f40c080850c3a034c21384251cc6391c25784310c0a00e6070836112f500160c085a30b2e0014068856909fa00fc6168c3f031a064418c8bef007231fa01fc00501a215942b485a30b2e17642d0818d03220c6401f8041065601b40ae8519090a068c2578c87140236b44fb4041818a03340018073173500fe00788010082026401f4073808a00de28d807e800b003c2d185970bb200146278073187d00460708405017d001600780371b9201e404c804101320cac6e4857d030212bc00286e50cd60d840c08bce800b0214316863f00220012020c32b001e15f40c080850bb6176414a804104ee036439f8939095e0f4461980bf037e191204ccdc91c8d01e66e4880080eb186405f4037801e168c2cb85d9006e308c612807386560c441b3806386c227ba01bc00f006e01840318427098a1334039807500f20262057c4010ab5026607581a91d2901e60df832b00c215f40c080850b22168c2cb85d904e60974320863f0622175c36a86e50c6e19ac5e78e030642280203ac4270992119c2be8181010a30dc6208c4301c201d2039c4270992119c26284cd096601842be85db0bb20a541fc8079065601cc6288bc104ee24d2039c06103020214200809917722f1407080bf02fa185c5d786d500e625d204cc4010656176406d817d126a09dc37d4079884e1324233857d0302021461b8bb71882310c06c8075880202fc2f98617187a1b54039c36f077e23e2031c0610afa060401f8801065606fc2578c830802021462a80e1017e1854372862d0c7e0974008c27302f200445ed403f8bb60a541fc8801065600fc020c4af178d00fe2ec893504ee391a01bc57d030202140018b99174a2e6c5ce806101c2100419581bf017e1854372862d0c7e09741398277171e05e45c8801181f60592007c0030b46165c2d0800f002230045ca8037181e31a425985df031a057418c8bdf181612142358a54806f0abc4f44011806e003c008839f0322293a01bc00f0192000c2d185970bb200fc0208ba3006e0c640318c3f015e09c2031cc810bb20cac50185df032231fa020c00f0322168c2cb8037063200fc008839f001e03242ec804104e202bc036404191660cac2ec89ff0a6238ca01fcc19001d00e607e82a900c2176419581bf1406084c25a80ef0c75004e2ec89f28023021400780d11cc6228470a803918ba309c6328c5b17120dbc27f818d17d203f40208531187200443c18c17007e004c2f586e50cfe25e44a64041831a168c2cb8319184e03444508c6518b613fc2cf851114d100e600781910b2e00e400780d11142167c28880c5019a01cc03640398b2e003c06888a10b3e144406485a30bb200e46408041031a0c644fe8a6914da0cac1a0854d187e28441628a6a8073003c0c885a30b2e00dc18c800f01a222842cf85111cc603242ed85d900ea24dc143826d04e20fe413981b9013100de0c6800f80061764007808f04e200dc0578b94806f1764007808f04e2000c01b80af173d00de04280370bb2003c0478271004209b413982870f06060401c807900c602be0768021003602ba031c00300c62e8a03cc0f50ab9018e0018bad081a2e6403080628073060404280370bb2003c047827100420a1c2d1859f0b2e176c2888039063201e405c83f9017632040208a308177176c14383f9011e1764136827304e2165c2cf85111cc606e41298099813228c45198553146d02660428bf7190a077c5b58c7901fa026203cc5d9001e023c13880210f060a1c1368273006e02140c080bb01da165c2cf851100f2034a05dce151cc6018c05c806c807300dc70a8e630bb2003c0478271004209b413982870f0600e405c815100c502e607a841901a500e62ec800f011e09c401c806c806f1764007808f04e20a1c00185a30b2e176c2d0815b07f202ec2138425006e30346028b9500720c645ef848b08e628b201bc00f017610942138037017102ee2ec808f04e200840e98564806f021401b815b001e023c2ec826d04e609c414387831cc60d3c4658063007202ec6168bef18e631ec5df8c7f055203f423980db0c1102ee1a78e63010a0a1c0ad85d9011e09c40dc826d04e61e0c4fc80fd095e320c63b8c1f178e02661b7803f01b6026400985ef0c1d00e601580210b46165c2d0831100720522031c00317322e945cb8b8f055200fc06d888f0131003e2cf85970bb2003c01b8097030205fc0c18c5d184e30e46328be90d1614c42888c5b09fe394201bc03718020d3c3384037869e060a007c00f123e000c2d18597006e0c640318097017a02ec06a8b9f18ba309c6328be901da) (ReplayFast.packedGroup 6 0xdd42d5425f861e167418b425d81e20b8212dc0831cc901c602e807080ef017403b420d80c2083209bc05f026d092636e86ce848b1b7435842438dba1aaa11bc6e70c9108c636a8660845b19e432e42298d4a1a82112c6c90d75088e36486b284431b2435642098dd6082210fc6eb0d69087637586ae84271a8c33142118da61632107c6d10b190826365858c83bf03f402f8e4e83a7171471041bf80d637120dcc0f31bb102a604580a8835716cc183419f80d208720c3c09107b5060e04883de82fb01a4110417980d2087a0bbc069044505c6047827082df023c135416d811e09ba0b5c5d9067105962d8845e82c701ac1d9414980ce0522053c08b014d029604580a482b716bc27d413d8b62119209dc5b108c104e62d8845c826b16c423141118b660c1207dc5b3061103de2ec833a81df176419b40d9811a05aa06ac08d02dd02fe03583b4817b01ac1db40bb80d60ec205cc08f0dd102c62d98dea815f01a46d9400380062eaa04cc0031751025e0018b9c812b000c5cd407380062e5a037c003171d018e2a085dc807b1b24326403781ba1992010c3f10bb9007e739863e80270644264400f81e6111a002c0030b46165c2ed85d9000a058430f806306ce0c4c09d800f17463174627806506c227bc0098795187e095c04c8295052601140718e448027168c2cb80050c3e0c4c03183670bb2003c5f78c4f18ba0d844f7805f053e058409d8c2d101e062c7258bbf01b2004c0108c3e8027380c12b82ce801f00140b085a30b2e187c189813b00c6023400185d90112062c7258de702e205cc015801f002605b45cf8c4917762f5402f80eb01b200f401b8795187214c413b8c65012a003c037860f01a6089462d86d5084e13f4340897918c500de002818b1c96004c5dd8de702e62f5401e816102da017c0318c490bb202340b8802b0112309c11786c7053a036470182770c21004e002818b1c96168c2cb861f0626018c1b385db00e600dc3ca8295012e004c11f825b0133176403cc927124a0d044994013800a187c03183670316392c2d18597062601cc2ec808d02e2006403c8012812f001430f806306ce062c72581610b46165c189813b006e1e5403980eb0bb202340b8801f0bb60b9c00980d308360fe201bc00502c2168c2cb861f062604ec031836707a201cc2ec808d031605c407b8de71c9602242c885db0b4200dc2be801307f237240ae86710bae12140d48099026a18a435f8619017e02bc06c8097178902be62a8c5308d636bc52940998b2e16442eb8be717e6025e1b08daf15a901e62ed8dcb07f101ce044818b1bce05cc725861f00062e745c9893b171e2e4414f805f030a00f403980950c1a1b9430a80af017e2e942058dc9175501ce001827304ee24545cd4063800a05840318079044e0444121807280f3018c03480050c3e02342d185970bb2062c0b8802b1bad01ce031879500062e8c5cd83a70a622eb2031c0050c3e023400185910b46165c2ec83190316392c6f3817102e600ac374807300c62e7c5dd8bd5187209243288305182e1ce403c4063811a17640c5817100561ba46f38e4b02c204ec127806280ff00b400c839a80f30bfc4894073800a062c6f380f102c2187c2d18597063204ec0398c5d187214c40d388c318c901ce2ec808d031605c400c801f1bce03c47258161027601fc031c1a70006176c5d18b9b0a62004c5d6815b07f100fe032807e8027004c503403780be01845f140058006001401b8b95007e091c5ff8003172a300403485a30b2e0d9c0a883610626087445a81c1046a2fe201fc037000a1e541d38096806f0014001803f173e091c01f8005006e31243ca8c3918ba000c5cf85a30b2e176c0a8831300c631942988073182e0a4c13a8235113501ce0018b9f01d601a4734406380d202ea01bc003173e0264121806901d6176c3ca80371c3a0a5a01fc005007e091c039403f81620cac03c80050f2a168c2cb80730172054418980bd007e176403140bd80d2168c2cb83130177142c11140b980f20d9a039c079000a1e54039800315fa1c7a039c003173a2e8c2ed8bad00da37242c38072816300143ca80031736091c00180050f2a2e6c03c8c370b22168c2cb836706c20544189815d02ae175c1828a15116a0c7c4c24079800a01a43ca80b1048602642ed8037052e011438e4037848603c403485a30b2e0b7401b801b00f20872058c003095a2e8a01bc24301e201a42d1859702a20c4c01b82228133090c03485a30b2e17fc03cc1510625010608f85f480230704101400f884a29c2002c00f000a301c0088bff1b9230240018b9517f601840448c010afa0d9c02080af030a05445ef40418c2e1b5431b8040802300146038089001e30340018b9517fe30042d185970b4200441b3831106c2285c25a8a0b141a13440a8848480233034600867117f601842be8bff1812004430b86d50c6e0d9c020cbfb1802168c2cb83110e920d843b8825e800b003c00185db010a00145cf8c5d184e3124030829d008202c40c88dc907ca161c04c8079015d02666328c270b3e165c0bf8be90d16144462d84ff02c6190a020cc2718920a740308003173e021404c804102fe02e2020c3e501c2100405786130dc61a4402084348133312461382c3013102e60a88be88133318c0c18003173e0a74030808518be))))) (q (q (q (ReplayFast.packedGroup 6 0xd9a0e2c1c502e115762de855c839b12540e644ab8b6212aa1eac44f07a9065e0cb857884b7035c12d459f810a0224603841d180a021c5fe879517f61a3c607859f0b2e17c22fac19702151176249845c8be7013c10345f189fe144401e45ef85e20c422f6c49d1bf917ae2df85e08bd31b0c2b845d7838205f22eac5a906291646175816a837706ec115820c8b1b014c09845838b8216ec2df8b8488ff173423f831481c7118c2b8404581c601122bec4e7006115ee2db88190bc106fe1b881be85831424160410b821625222bcc41f09890dae26b839d0a9e0daa2b6c051014915860338561077a0f0469445698b4a04d22b0c06700ca32541dc8c988abb153c280455b8b52167424541cd8b9a07322acc943012914de2d28599090d120e26b84ea879b11441e643278b6e178212cc54501460ff2109c1db09e500ee01d807789421f4a01dc077007601ac032821319c2367c1e08e0d0ee501de12c872f0076084c6fe806700d6120c06785c30b8e14942b3877700ee0c9c1e587c50f82153c3e344fb82be047c6ed4259807601ac03480670426120c29b84fb1ac6096468d453780ce01ac24180650466336403b83bf0f7911762e2845c89f701ac0348065077e0f2c65a44f18eda0aec3c2445d80d6019c228848680ef01ac033806519c232742368cd8807700ec035806700ca084c241807719c2327466c846d1c1a1dda03bc03b00ee37f2193c06b00ce369c6d1846d1a61096623687bc80ef00ec10985c30b8e0964391852500ee1dfa12cc0cf018601a4119823b1ace186c6aa4213819e03341bb84c6826f00e412c81368077126c01d80cf019a01ac0348065098e01dc29282131ace32ec6b185851aaa08ec29b42138076033406784c700ee149427e821308ba161425084fa842701ac0328cdf1b3a08cc29b407789fa033c061806b00d211242b38d671b3a13fc6d2403b8baa173c06780cd018601ac034806700ca008c00a84a10936131c2ac844919be359c6ce87750466097c18a84f105e20e6c1ac8d9706be00ec1de8327042601da2acc5190fb1155e14282d88aa301a403382e9062914de39683a10e5113ee27d87d900ca14dc27f83a10e5a08bc29cc233198114de395806b00ca08bc1198cbc89f701ac03287290f8208bc1198cc109fe32f2278c5150a461cd222ec0cf01861172268c5a50b52073a267cde902c513360638568839307240cf44cb870216aa261c1c502dd12de2d98dbe895f01a40bc802701a512b62ec85dc895711442e685aa892f13642754489831e0a82021c563008511f62a683f109b21a9c10f853288f7152c26d853288f31514051829488cb150c2ee446384861b12230c08b011e150c0fc829688bf055c07d445d8af2112221fc4a31bf910de24b8376886b069c0d9870c886336dc2f144198a7a1062209c08b011e0b44209442989220e9a20cc091011610f41fc407189b213b201ac03500e1104e29f82948823089433342138426181a207c44907f1103629d85dc8817014405441cd8286114409c8485090e108c26141cb839607342d544098b7a178a201c19101a5100621280bc84cf099c36b43f189b213c2137c05704dd0fbe2b883e98bf61b7a084c10912910f9602b803087c3139415ec5cb0b550a6e0638564803f0a6c15e801f0e8d0f6e21180bc875314d419f825301dd08a611486f30d3e08942a685330b1217821d2c35105e203ba1cec4d709d90dae281834f843a1a9a184c11f02210c1e093811085031674088427f8a9a178a01ec03d0fd60d3c403849d0fb500f613f803d0e8509fe1a788070b5a0dac2ee85450f9d00f6184827f0ffa1f6c0418087027216a41ed869f007a0e74183828086d70c242d081390fb509fe1a788071016022404180870a3e148c4028737056a09fc323821f06d50c263e787db071e1ff41c2880309b20c2427582430d710e760418087050207446f84397872e00741ce43778b8a37f21a7c34f0fb60ddc246816508a21f0c24787e086ef0ddc36c83a486ef0ea43fe86b706ed0f7e175833c87bb173c29343db90160214044844d08a21f841eac4b509610ea61a783a90db21f3c1ea86b707b60caa1eac3d5071e1f6a1edc80b0112021c29d836b10090f562d081350fb50f4e17581aa87a30bac08843cd871e04d21dbc143076b173424543b385d20dd21d8c5cd06250eae0f980fa8753202c2db87c30ba60d3c246848f0fb61f841d3c45102c90e9640583a38b6e174a1c3c2e903550df61c7815a86ef0c2440143758b9a050c189434f869e1f6a1b7c5b30bb90dae401854d0a6d0da62ca85dc86bb17340a1849509090d3e090870e869b07ac15340638b5e018a1a4c12b02690cee27184e100610ce604480870a6d0cde09681aa866704840b2432b8b5e177218cc2eb01dd0c5e1688586861302240438308861f04b407d430d86621ae2184c4d90a710c1e0ed8764860b01440534303847a0fbc46642e79a1a13fc6834045808a029a161c54507f503b6076804b05850b3e100820305da0442165c58f0bb90b1e1be837b0b55077612c81dc858b114409c42c3849e00fa160c42502c50a9e1748df0854b160c2ee42a386b60bc419e428b86a6034a143c53d0bb903fe07f814884e3012401f426f84c60e6a136c57f0bb909ae017839884d316b42ee402181ca0084053426386ee) (q (ReplayFast.packedGroup 6 0x8f658885ef07ce08f42ec826916d917be43f86b1047a2db4261c59b1c3d0e06228864886ff0e941a88121098604d42cd85ee861b1504256423d8c0208f42d8830d07ce12b2186c30d119a0dfc09a813914b60e941a8814f0986097a186c0d1061a04d452d86a1022e048406c430d8b3616a452d83a506a21b5211ec183005e05bc2fc40f7891a04ea026c04d0149026e04d86b9061a275c34c818307020dfc18680f716da185c52d40f78d3208f4210841501ee1bec35240f78d320c340c1802f02de03dc2fcc3a514b503de34c809b01ee060c1b9837f0d610d4e090813c861b026c18685f9093a0d4c26945f981360c34313823d03060dfc210851f0702107428c86170c920f3c31985f9162d18ce5338af3168e18cc5ae45f996162c3c2fc8ae68d7f076c0ec88968c93124c324430d81360c3435cc35304910c3618686991629162e2c583008d671acc07746ab8b96139c2d54409896a2d3a186c699047a026c204830d0d3226ca253c3211155126e0b7833c861b026c35581b30c4e060c1b9837f0d62189c186823d082a108437d8183005e05bc1c0802d01a210741e780d90d420cf42ce849b161a129c58b46b1824204d2355c699047a026c20486a58d3219e618e8aac895716dc255462b9b82174a255c41d0b6217642dc85bb16d22d44530845105e219e431584ab069223342738de881ef060c017823d02de00b406880f68d33026c313c5b10a7a12b22fcc5bf09b2154c35583a10d72091428044a790ca206c0ed86dd0d551206092803088131054124c49f09a506d61c2810f0269059e31389c08137092429e86a502ce092429e809b081206d4594440982ce17e204dc167167a059c4e082490136189a18bc53b0d3109260b3818307020dfc1248167062e27040c1802f02de1ac218bc16703060e041bf823d084210544e0853f062e2aec18e8249967a185c5204167849214f435281668493059c240823d0842105437d8183070214641bf8617148e2c140c1802f02de0f3c26d85bd0d561bcc20486b9067e03bc17184a7049110262a986ab1c5a1022240c23d02ce03440c1837f0702185c1ad8421083a146401786bf02de03bc2ce848116122c14572863316011c7625a86f28d7f16b437446178b5a176417885c70b55163e30b816e861b14ec11e8183082a108418b869882cf0c3438e853d013606d4256858f0d7e28ea04dc53d013614f40b3471d861a08f40c18415084200bc37d816f074a28aa37dc53f062d0c3637d830d0352214a186c6fb061a1c3e0d48872861b0c7418646fb861a2ad418e8b2c8deb0b3414c430d938a271c4dd8353079e134c246830d137e267c28d8650861b0c3435546f38d5638b437346eb8a7a09a2374c53f09590cae29d832a89030dfc240449b8a22146c0cf44818936120230bc4e30c2d06d60d681b486a710541a946e78aa616f42f046e586a21a7e10c869e8dc70c7456b4623805e05ba1a9c43d047906d604881b5095a0344311859506ca37e407780d9005605ba151c31d11b906d6466801d06a606d405240f781b20a8c07b46dd8d72090c1ce46db85e20e941a885c70dab130c18846d3863a2122368c6df04461402367c4db0aa6186a365c3510d930b541b346c78b960c5235fc3a506a21aca35ec5cd0286121235dc2d50b0d1ad621e84d28d67130c2f746b1863a2aec1d28a408d5f0c7442b44cb86fe132a356c31d12811a66017801d0d311aae26d85530a651a962d684ac8d4708b418046a185e20d440b5469f8b9617ba34cc38106e6056c29081fe809f013c053464f948a193c4c54697863e236a338c31d0ce11a560f782928d2716ec56545f98bf227022fbc31d0bed1a4618d88e68d1f0c7c46a468b8642229a310c4150c411a161a883668d0319f42f1467f8aa6102433ec33f06cd19ee18e8aae8cf3176417883e08ce30c6c47e42a381b20a8a337c31b102d19ae2c382cd0a55199e2d884ac8c67154c3194665919a10541fe466381a20d6a314c62915bd0d261c883488cc31ae412184968cbb128409c4657891e2d2a329c02b02e1191e06886468ca30c84454464f863a2822326c31d141d0a2e22b803082cf059c168828b0c46008c46643e3833a034a0b3c5d901221084466802306e6096422080d30bba059c2ca818f02d50cae2ec832a8517028c04882d1062e188c1f184410516059c06946498b8a1202323c171005e2332322c54f1235190e18981058326041406c4641863a2ae231fc0f3089118f621085648c770eec28046398d8615ba31bc2c903de0a62319c4b50c6518d62de854f0bc118c63188b3a8c670e846d146318a9e2cca317c54d0aa62cd2316c4590b5518ae22c8145076918a618d831d1215189e18e8aba86a710f4181409b81220b4431188cd004600b41b9862501360a2e2ec85dd07fa1654220828b02d5026e16886230bb2024404d80d30bba0d4c2ca816a8c4b062c06c46238876188621085868c3f152c59c461d891e246a30dc3a10a0118662a6857a8c2f070c0ad44778746174c2dd89d0826704cc23b46158a9a246a309c31d158918363068adc8c230c74564460f844a1bc42f14393872607ec0ad45f98bf22aea306c31d16f1182e2a784088c0f062c069460587260ff2301cb6d0c030c7456845ff863a2b322fcc31d16790c361868e168bef0c7c46f45f185a2) (ReplayFast.packedGroup 6 0x279a3a5c5cd0c59046608c80308e930bb417780308e7f0bcc39f474780d21b6a3a2c4cd0b0d1d0e2e681430d1a121c06881628e7f0bd401844a7863a129a36eca990aa62a4a338c6710db91ce622784b508e91cde6da80310236059239ac17b033a2522371c6e3157d1cb605183f88e57050c12f4729823e03ea38fc5a906211c761a089f68dc723c418d89c487c70d0450041a5834a0f8a34bc15902f50956188825506b119c6338869715a91b764ed88ad0642268a36dc067019a19261ac825e89eb16e45ab438189ea0e044ca45e18bc22b0227ac4f50c911ab618e891688f711ec55e430387f20c0c1eb88228d3b2bac2478b1c8c9b2a8c2478ab28c970e8c2e9831d0d2518e610a84d08c5316f45aa4627818a0d6a30dc62913cd18662ce8dfc8ae70dc405f453389b214ca23dc31d13850fbe2a683ef074510762a5861a87e31aa431c42f98abe161a0c1c1a901270be40c183f103060be40498b61083a274c18e81a71599107620e82f903062c921f8c2f114ad0d26326899085f30fc41788a5b07e216a423d82f9091a0cca17cc34905f20fc4178892d03b61a74530434985f211ec1f882eb0c32277217cc09307e216a423d87f30fee0be417b8349162911ee23d83f086930d2401883890d610fc60d386270126180c1f88e050ae6189c35685730c4e192c0ed831d1b621a762db82828c9715cc37186268ae70fc470285728b7f17242d5857d89ca15f22b9c0930c4e2d3c4b48a5f16e610242df81db07ee1794373833f0ae62d9a1f8c1a707e2189c18e8ab48c4f1b6c313841d13ad189e36d864b0dba1c7436d86dd0c961a7430cce05139212d430c89d90c4e26ca38ece050da91bce35580308dbb107436dc30913751b564e4848f13591a76597841d13b91a661c481348c97024c32589da8ce7015c1cc8661805e080a325c41d07e117fe14f80e112f517e60f181f10061179e4cb831d142d178618e89c68ae7172c339447d8b9a3862218c53d07f90fc60498b2c87ab17fc4e943a9863a26f21b1c6610d650d4e129827c8507174c6e080708127060c04984ab1649090e21886c08127024c2558b288127382c04986db095628ea049ce090126090c2fc833f162e26cc58189511616076c1a94243945e024e70484d90bb21bac1ea828305e217e419f836304860ea4049895d0b7e113c25a85e50dda1aa436682fd00e1024e0ed8093169a0d4e2df84b50bca1bb4354835307e1024e0ed82b70a9a024c2f384a906a611f21d4c91d1392276425a82b70a9a0ea42b8424385e21764375896b13ba2dc40ed824286c7250456b8ac313462b4c0ed85bf096a17821a9c38506a50a0e2ec86eb141a24b452e82b714c215344c781db01260d8c524409389b21bb437886a9046e1adc2fd83f1050614cc049857287ab255c1ea847b85e228ea1eace090bb21bac55a85ad1476171c2fc8699067e058458d8b2f13762cac23d84b503b60adc2a686ed07521aa411b869d0ae60fc4141809307a911ee58d8b2f08f62caa121c64b048601c22f0c54d0bc20fde5bd8070879f07440d5409381260e141e783f68d73048425081648c1f183c359c4d90a690fde21583f68d4b076c1ce46998bb2126c19e802b005e116c0e545478a8e1772346c485090e108c262467985d60c2233bc4570b5519d61e7838507e90146028817a8b130d6c0b54183830618cc58143a98d861b0435b8db70bc2179c2c483a887d3066c1f48e16857b16bc26f82bc8ccb0e2c0ad464991460c844c2462389c607940ad46058a82027c30245eb85ee03ba2c7c38109eb0c7418f88b489870c7418f88d6881f022c04880c10196103a258cb1b165a123c57444ab82421284261816488170694205817a8927136c2a585348307060c175841d825a04420c1c633030626ca206c2f705f200c21e6c08d011605ea1c0c8c5063628521bfc66507f50cae2d7840c864f1534193423d80be39c20c1c1830c662c5a114c5cb0d19060e1148183071e176458a84f504d108a611e8183065618cc1148b1286c712d42f542298a9a2c541148b0b096a0d8c55686db145d0d8e58585bf0bc21bc42fd8951061b0adc2b8418383060e3c0d386788307060c186836306fe28ba1b1c54107f6022c04f831f06c622fc3bd8121026a16946da81e506f90c363198678847b18cc588422988a2124c09c419b8a9e15ba0cbca5f063a28320c1c0910306107c0cb84c5033637e20c1c2fb047a026c18681830bb208a41348541145d08a604d823d061a060c5308e05047a026c18683cd0a9a060c04883cf07020cfc20e8b0b089e12d46fc822902c212c220ec23d01360c341e6854d0306297c52484ab096a0c9c37783311b5e174a1c0ca5f1b5e246a0c1c3a50702188c0c143cd962629741c0c38f0a820d8e2c783a4861b1764186806312a10c3620e85d9079e0c34324838106c60f32339c2f10d6511ee2a685bf0bc50f3656b8ac3096a14543798ace86c70d8c09083cf14c228bc1e6851514921c7452c435389420d4a1b1c5c705e21acc15b83cf067e14541b186750ce61adc6db847b16d2153429985890bc5192e15b864b0cee36a412980ef067e0d8a324c5af0bba150433c8b14861b16bc1868b12847b08f459446338b5e0c322fcc2f10b8e1aca2f7c3a10ab90f9e26b839d0d4e08846db821d0dbe18d42ae84691c2d))) (q (q (ReplayFast.packedGroup 6 0x196c19883011c2e043c246815f10ba050c24788768337092c1d54043902a092c28e887d0a9e16b42b583670086177203ac5d900ea09a4441407590aa0ca40e8883f06a20e9417882530d92220434f887d0a9e0dd443b83e710f608942a7870b0e1207bc40f82b1057201d40cd84d50c8a15ec0c484051c5501d641f870b0e121b1436083311b6e385c3058635091a12cc0c483b1069621dc4b184b900e908960e885710d861aa411b839d10f607bc13e881e80fb215440a846f10f611c403e82af059220fc153882b103e220411286c30ae2099e2a6887e844b076c354807110fd082e093886a80fb2154237887b102a099c2388881041620fc128887b08e2099c0a8833f06aa220c440870d006e01f442e852701a6089430a887e844b172c246848f10d621dc2288143075e121a105c8830b6e1c2c40a8709041620fc10c887d09ae153c1b585030446091437886c50c6a182c0cd857103120a7c11281db054e20aa238c2d504ce220c2db883f0a3621f4238825102a20cfc1a8884f10fe154c307825304ae0a4c40f415182a2097a238c2d50a3621f426b820b08e11356247885c898f10140c485fe88e316dc43f85530a06088c378867e88df2054290888104ce220c28b887d08de1694270887f107e11c432283ef09770cfc40d447190ba1234247874310ed11be431837d10d5099e13383b58a4621ea133c2670a3a21f42a783b5055e0b242b8881f0d861aa41ce81db10560a9c41f43b58a3a21f41b286f1075719f430543658a9e135c11082230bf613ac2ae856f07722172197c1f3054d0a7628e887d06ce0cfc11682678a4a2202116c60b16f60e72112c0e1080a25ea107c4d90442089441084ec84131554197406b80d2019c36d82f1062900ee2e6876c806f00dc3ef803b0b9a1dea01dc03b0b5201a40338816807700dc3ef806b00ce121c24a87d2806f00dc3f4803b0fe601ac03480670ef6172c12f8077067e14442a487f90c3a1efa03bc06900ce016e2d38599062900de01d87f300d2019c3bd825f00b61d7c18e80370f560d443c9405b8ef600ec3f980770e5e0a9c0e881f30fca135c27682210dbe1efc2478e16806f1dec034806704be0cfc01b803b0fe616ec23380770e5e033c06682e50ff2131c02d87ef0a421efc3f2848f09ae385c13386d908e21b3202dc4fd019e01ac2b5854f0c8a159c235846d1b4500de01d87f300d2019c01b805b0ebe0c743bd87ab04be0d4419f87f90f260b94116848d041e00ec3f985bb00d601a42e9826712361b5c237854909fe08243f484d51019016e01b822d091a00ec3f985bb00ee1cbc06780c302b20eac07d87e503a2016c3f4851b0f7e11242e9856101bb1b641c2880880b70e843df403780d6019c0328c97041e119c01d87f30dee033c066806900b61dec12f83b51a1e38443af831d0f560d943fc84c71a3a34bc06e829d006e12e425d8e58876b0564116c03b0fe601ac033822d1a5a123c3df422d8fa6019c032815f021e049c090875f1bb61dec01d87f30b7601dc397806900ce019412f8351067e0d943fc879304a20b940e883010cb208b46db86e10bca11a41d1420f80ce01ac0348d1500ca324c03b872f019e030c3df83c10742345c3f4851b089100ee01d84b300ee1cbc035806900ce20643bd85c70a4a0c543f7851d0a4616a417187e90fca1efc1da84d70fbe17041d08471041e088c2ae87f8903301dc39780cf018601ac033806500460054292852310321efc2248d2b192e0f1c1e58d271a5a12841cd481980ee1cbc29280cf018611243df851d0fd2148c01180150ac20e841cd845d0fbd01de3bd88190fe601dc70648218d6607441298292814f029c14c45518b96154240dc2af06cd206618f875f0ef60ba418387d2902f0c543bd480f8a8615a40ad480d8b961442102ce1104090dae2de836a8587028c16143938a8a0e4a1bec54106f9202e2e3843e90131aa4279480783d637c2402c1d109e5200e24f8164900307ac058426784ce0e8a3fec0d10ac90106290804087f7022c04883fa828b0514243816309091fae0a283148e971cfc3a547e1827e0c521d8c1430d7a16a41d84197832e263a3edc4e303ca08540e7462982820d62206c5b70c510436206810c8f8b04841e6410d9b6a0434018418b831625223e1c457070519de178847c8b07173433b44f58b0613d23cdc171052d010602087c3025a03ec08885a90f351f0e0d487c2808301043e247cf82e61f1e2c8818f0b111d963e383210ec91f1e4cd831f11a51f160d386e389861b8a348c691136d1a3e347899c8f87069c33847bd838211f204ac2e907c101be04b809500dd18b61c68453026915662e4862c84f70234047833c84f302443de427784ee35ac68182791a8d09de13b827504f633f213bccf304ee3512039c097000a156403942d9862e061a130c0c705b10256410826104ee02523e0c1c302d91ef61b98030808314ec2d780410bb91e6e27c81348ab320742ac4799919a00123cbc12d026a1e562d481108f07127c09e47818b4a056a0a9c153062918a62c1862882f305e423e41638846058a39bc321118d043639b811b02d2054c08642558b9609523b8c5cb0e7e16aa1f1c3e314291da61a089f08ecb0c7445246519b7222d2253c4a713420c7c46c44c3898619444cf4751818a0d623a6c99904ae) (ReplayFast.packedGroup 6 0x11441d3849506ba12041b8813884e303ac1384225802e08920a3c4bd028d1cbe0b185368da71b4c41247218e4220ca396c1e103da00c2390c721106900d606b80348e430d04425467b8cf626d2347c90115b60c6c4f0468b8d1e0c7434546e796ce2db43738b7282f305e451a461d8c3a299a38fcaa7135e0c7457d46e18b3a16542d185a9026d120608b84808a0716f4281406f9c6a01ba0cdc2d103350d7624a835c89eb173c27a417382e61b820dec08303790c0622883008e3b064c71346ab8a7e1e6a039c5d900e513d62db84f48c570bcc355430586e20dec09a42a181ca0c120cac195054117562cd85d48c37186c31583c3077e0eec667461b8c361c741e483c519a91c766c883cb1999186e30d8d928cfb049c1d344ad895a024a099c44d026619f2385c70b13ad1c3610d81ce820f041c07f81648e1706a44174333893e0cca34ac5451c3512b62a284ac8cb3170c6fe461b8cb2366a223c54305921a52079c0f3088e134a2fbc61b0bee22c419089a88e131c245c08553170d1c262a6854f16f9179e2f38a768def2e145c6854b1715140e26d85530a051bd6273817087e315341f884968cb7153c03a4619832a0d6a2c5c6191be1004670882a702460042276c1db0d52196c2c584ec8de70e14231421189ae170410846d1858e02ea249c0c1019206da145c2570925040e081828a8a6b123c1d086d11c2d104609381650b52114c22a85f903550cb629a8411065901f6174807d0de51bbe08080d88dc3040431246db863a277235fc71d141510262048b7282db00bc0b646bd8a7e07b437a469f8e9206aa344c391026908161748123035501260a184990d02086410d82a70092115c1d6848680930814029804902bd0816018811504091a06174847c8cff151414c44038122107c201467d8b3616a418944658b5e1192283c3a10a0d196631583c719ad01d626b807484c701a413143a7892a0e9a32ac54302b518ee1c288048c1316741844599806236d434c43e58a8a1cb2160c5a70b320c42131c1c104c509d607a86548397101c1568e86826f072c0b8405f8582109413a400d830a017c09b8e870c1225640068038826f0024005813684c7098c1f2463781d63752315c62b19a20f046ca462b87720ef466e460d8c1a278a30eca0f068227ea242ca11068227f21f1c3e314ed051e0a385cd090903e607c8e6c85470a8c457413180aa04c22ffc04b007d17a61b9839a8bcb0cf40ca80ee8bc70c7439044ff89fe1d6a2bdc12d079915a608f83cc8ac31cf418e87408aab0c743ac4501863a1eba27fc31d0f410fee2a0838f07f513be2a1863689b3150420744d58e761d9c18d87b884f70bc413d43df811e02341ef44b983d61ca2238c53f04d111be1c7856906f9118e2dd84178c56125a0e4c54d0b6e174c1f781c90dbd101627181e706f9096e3a7825a87ef144429343e78b5a16cc1c041d7915a274c0eb891c83ab1afc4b381d511e9010e0218884876b26ac18e8aa287630c743ae43ab834e21aa185c3f704fd0726157820e838f14440e4830b0b55067e344819f038e37c21d2ccab07863522135c01b04d50dd61768df086d70e3c09c43658e9600c21aec4510b9a050c243433188a20d72180c42909220ac602a8138853b153c2de8df684fb166c38f40bd882e02f2079c0f309a509d601480d284cf099c4c881d5125d099e0ec81d7122508960148398820f041c0a4421d803208720dec087010a33a200fc1bd04ea007a10ec02d0731066e29f829282f3281c18e898881c7015c103409585d21ef40bc407d8b66025203ac56f08c613aa021c81510aa010c03e822500ea220c292888110fa153c0cd82af0592207c431854110f621fc07185e883370d9c19f860b0de20d941da40758086066c112887d102a2154021807d00ea0872125c12701f501d629f853b103e21ec43f855301c61bb403a4225902a146c40a8517102a2154021807d0a3a220c10ec88110f616dc43f854d10c6151440f80e30d861bb42b884bb04fd038e35486b700e21acc0ed8257105602c4427407d90aa01f4071851710f5038e28d888103a2092c28e827d110501f642a81d110fa038c440853b00fa21ea071c87d03a2038c19f822d10f6066e2a0886281c72154125836680fb0e743538db700ea220411684bb01c501d616a867f10fd010e42a881500fa010c41585b300ea092c0cd88810d92161c019826c833720540f9887b03a2092c42e8267053a089444140f78c5613ca071c54f01c60e7203ac54903e621ec0e8885d00ea21f428e88830b6e147444180f7050621fa07bc48d091e21ac43b8127074d01d603a888105aa1b2414e833f0336220a03ac5bd09ae0e74353821d0a021aa436182210dbe15bc2b883bf055e385c14e8882808701f442a881500ea213c021888101ee149444140f783a220fc36482e50b6e148443d833f0a36217443e84d701ee179425982b10db2174c246848f10d621dc22886bc85630b94354865b0d9a13bc180844d070a043c09a886a81ef1bb437786a90cb61b3419884ef060211342e98385021e03dc435419b89ae16dc2f1891b0dda1bbc35482450c7613ba021c8150086220c41f81d10496066c43e851710f609f642e8267044b16dc34086ed0dde1bc435483310bf613cc2e983c50add066e126884f05ca07440cd86ed0dde)) (q (ReplayFast.packedGroup 6 0x1adc2db86150a9a0fbc30e80790d660ae414182b704ae007a081c1b30e6e040c3a385b7147a27d44958a4114120d040c547478e6e291a20ec67d14750f7e093879510050d3e3bc8411147104762d4869905d9040e1ef810281f704741a780fa85db0bb408e868908391cfe1a08614842f255c59482571515073e10b81ce8e6f049c21441cf84ca073a35ec6bd059d1cb62dd8a508d7b099439b409d813a1af2053c01b03c2029a027c53f009e066a242c48514d907c62dc872c82531a8456340f7825207c40f180f68e6f085c26841299be203ec094841c81ef107407b81108e5f1cdc50b461985d61864058472d8b762932391c04f05250b4e22a82d283e707cc39443a7892a114408c8481074d18666f98618838f07cc0e34619863218646fa46d38da620d222cca0b063a26320a2c45902891c4e22a81f503ca00c20acc15909a51c1e27084e302391bfe16786fd8902200a37cc42704911b462e78670828b17340a246af863a26ca027c04f05291ab6025815e88931ab449e444189c2112221dc4410876034a0dbc0c701a206da355c4d100291a8618e89cc825f274c18f88f4823b04bc08e469f8cfe059409c8389090119fe22982cf09020e4409e439989ce1694272848102c90c06180839885630ac40b2439987320b12321c2f106a2190c350462d9c521e6208ec11d006101f62e582190c2e16cc102807c8c2f0bd43f046138c26272a307c6af105908160f882048c0f2b6418e89de88d7281419088b682070f441758df103c607c42d985d902060454235445788ae11aa2fcc5e50ddd033606688368823127c20845bf89220b12066c1a704e20334394830905de0bb450d87c50f2e015c22e8a188317153412b860e80a30144051818a8b3316a4184458380ae0b3a06ec12701ba071a2bec2cf02c90e1e09383868abf049c708427184e2289a0c5c16508aa1cd2028c165027a1154229818b00a20e62138c271140915462d285a90da1005600a85828a7300543974365802a0d9227dc0150eb1071e00a81c6897b005425e44f1802a1cb2240c0150901065600a8194882300542084049802a0122275c0150d3d100e00a8402820700540814489802a15f2235c0150b7d01f600a807c80bf005402f4275802a09d222ec0150b3110d600a87708677005419d41a5802a0692086c015021909e600a8278883b00543a443d3802a1cfa1a7c0150bf10cde00a848885a700546e140d3802a034a018c01500610b3e00a8db484e30c744c341f78a8a028c14b4119871204e207bc0150252046204dc0150a7e028c14b803b05a605ec138843b07ca107c06786ab07a6026a067c02b04ca062a066ca050186047c4c340c3863a289a01bc4db0839005600a803680ef04b43bd833680d308e41198d42802b06cc00a40678a960c32032c46b1a4900ee051867e8047150c1344015802a019c1c28022802b019c00a80238eea019403b80cd0186127c16785a90d6206da00ac03b00d2019c03b8065091a0c8439180cf0efa03340618023002a0e6c24f8495036e07dc39481d101ed033e0f987290dfd01a6034878900cf00ec034807700ca1d1c0338e130e25019e0588551091a0c847098e010fb2385c36c86a90df207440f9839d0fad019603b80650e8e384c700870680cb01940d486fe80cb01dc033806509f501de03b803703521bf203bc06900760c7401b81a90e2501a603b80cf018601a4032878d069e148c28f85150e460b843c2877f0ace10d21a7c77300761df43ba878d00ce0194250845d02be1ddc0938753063637f4391859b0b86149409c877f0f0a0e1426b83a109d60d3c2ae44358a9e13c429c8d5680ef0334034806704be175403b861706b10c1e1178ca6860b14bc035c6590a5100ee3b6806b00761ecc2e5876c859f03340618309036d00ee167803b0f450b3e3ce82cf00d2019c247876d04be1eec19f891b0aa61ed2167c7b7059e171c3b642cf8f6e10fc01b405588d6348a028c05500a1037618380fb0f2610d4177849f01ba00dc2fc41f78b761dda06ec3070b521a640d38793094221a418385a90d321e4c24a8e1101ba16ec51640dd81f607c418385a90d32008c3c9849f091a074421a8607161a174c06e8582838f071c21a830705de16a4303812701f604d402b80310c5a0b3a0e3c435060e0bbc303812701f607dc01883050b620c1c2d485a30b3a169c70f8435024e03ec0fc87430a5e14ac2f881af0abe071a3c9c127060e1dee2d4816487ef09041fb455f8abe38fa303c2ed060d075e075815d0bfe04f20eac1d503ad09c60468606833f067c1c0423f847e09c23b3c083011233b211ec085047914de6dd86ee890f03241ef835886cb173424385370b4216a41b2475f863e23ca159c2b3057625fa2c1cdb502690d962c1836488d71d7c239846b1b011d7e6c1846d1b191d7645e8a530642282a3adc54b12190c4e2e583128eb3120409d431385d20c4a3a7c811106a0c8442446a38cde20c2348c69115611636487889f056e2382108c19109a504c62c6813102b507660ec86a304211d2e2e38e1e8887110c2c3474383d603ea397c08f1bc51c264ee84b5139111263978de081eb03d422446f78e121bda3a0c087010633e22b6c46908d634821fac3f90ada0fd21bfc0a30a8a0dfa337c66f10b11b4636885108e7b0dac2d2837c897b) (ReplayFast.packedGroup 6 0x1c60c6810680cf01c4033845680e335dc66183c31af5019e1e483bb198900be01781a900cd00be033867900ce03dc01780dd00ce149415b807100ee08945964077805e019c06e82b70a4a1112038c067005e12e406e81a5056e01c42908525019a146c1ab85b300ee0dcc1b88397000a04b4187826d0222102c12682e302c2027c0b68b7916ea154c5bb416d82da095c10486a682db1b74550409f9b0a362c1e08cca80ef0adc222407181ba14940cc83e2805f069403b8067005e027c0f98071044a07ac0b641f380ce069403880770f2e07ac017809f02db05b406e83570316085c6b7418b831618bc31841eb80ce01dc06e81eb044a092a0f5c0dd00ce1e5c125409f83d6027a038c07700ce03740d282b706ae14741f1807105de0dc41d682c30f2e12c4252816d09122cf2038c0dd00ce069403b82b70a3a0f8c06683570b6601c41128373000a36fc0b681f3096212942448b6c83e7007401680290882090439440718a3a13943cb81f30f8601c20f9c51d003a00b401483d700e20f1c123844080ef019c03b8371051501de06e835706de00140d280670b6601dc0f98523043e0e5c09687430a8d07ce0f9852680ef147427280770a2e0e5c1bc8241061d0de6304851086df0dcc10fc28b00cd01de3cb851700ee0fdc39440778b3a17246f884a500ed069603381a501ef15a407b41a580ce087c014842503490bbe048837901ed087e06e835709220014033821f06de0e0c1f98309023e0bbc39a438380ce0c2408f85a90b4e0f341c180f6892318f42928067012203dc06e82b706e611163cb8b2c843f0374248853106ae00142d9857680ef111403b821e8a63019c06e84b903e60d5c24880050b66151a248c067012203dc1b9828b8f2e2c0a116c6bf14a9087e066824d0c35062e5a1861f167d019e06e80671002186207dc4a30b15019e03388070b4612dc0c5806680e3129425884bf08123632033c0670a4a1242033c0fb07be03740cc80670a4621ca033c0fb07be037429885590946162c6fe81d10b6a21b4390822d00e21a9c354821f0d86290c145830b00cd08b61168b3a8ab303740cc88728a631474248c0dd033203ec1ef88728497291c504834113e903ee43580dd024e092c08881e30b3a0bbc2488e1f092603ec14b8868892303740cc44899b0e35b42988d8e88af33241de8d8087df2c44433886907de2c5a180c4910b7e0dc418044418b92122428843c788ae11041de83c71afd115e6bc8cc3078235da1f0c55908ae00c2112c57b025a0f8203bc397044a09ac09680770b0605921ebc44507ae18fa06ec1a701b9138e29d84e302b5110666283b9198d037606e84408a6f32d41dd8cb28a6708ac65d44f7995a35341e08d4a88bf18dc22f439b89f20e6a275c4eb196e0efc65a44eb87860f2c6af44df89be08bc1198cbe89bf32e411d8d5288df11bc65c44d1997235841e08d64873719841cd446f9aba0ef46b0446189ee0dba22cc23b047208cc69e444b9bfa165c1344441836621aa214c54d08950f861c48440845b2ccc1168b3e81bb037412543cf806e2c2a1bec6a90d6e125c33a853286930f84244843485db16e42dd8ac68333066442282b78352296c0ccc199056d0b4e1b0857083e315342a98a6a833306640f881a905da0b4c41c42ed83e206a4138c5cf0da506660f8819904e20ade41d81a903e109c624f8737024e04f41c281a9108220dc15b883c83330d240f885cf0c9e173c36985cf093e38140908459027a066413841f18b9e28bc0f88a3b05a6065a170c3fb08de0df408b8125067507c617081f1085228ea0f8ca3b05c228bc33e812703e20a5c26888410e060a0c17683ce885319f46d742e18b9e065a0f8c5bb0b9e1d7400f81f085a70fec09382d2852b022c06082e1052904ee2d2813a829310a40a4439383f215140d583930b4e19921c9c1f908c206ac27585a707250b1624a82c489a315ec093829705da0c22263c9ab091e26e2231cb1f091e2bb2202c0c105bd0dee1fd84050cfe0daa0a4c1d7093e05940af845503460522169c38f06f60a5c1698134867b17e419e444185da04421a9c0b1063207441a9443189f2096220ec25d0075046e095811b067509e612c827907c90c9e2a683ef0c2a0c9c263856e80cf256c0338b38851724fc55e8ab9051629e2208c2cf04ca13421bdc37d07f61c1c23740bf817e0dec09c42ed8b520bb20e3c4df088103760e380dc869f10f42184335810a1d9a15cc3350dc10a5e22986988173176c05c829680931724024400d8552003215bc48f08c500de2e08036803f007c15b88070b4612da15bc01f069a062e0f5824b1455027e0b881f6803f145c28d801e80fb027c02c401f803e062c709807d01ba21c203ec07d0315066624786f28317007c0c58a4303321e1c20841998e5a066453285d30db21aa442382578e5218ec3cb4199824e12340b285991101062e00f867d1485007e00f85cb05d2086418a814b1c2101f617485cb04320c4418a819900fa02c41ac407d8b9608641748311090e38440f182e90b9608641888315033238a4709807d0a6e126c1ac407983162bc200fc5cf019a01e400f80dd020706cc1d5401f8c32040c1138257003e296c52084110af61c4212bc48f069e36ba0c5c48f1645040e5308a47082215ec38c40798206107200fc3a30db2)))) (q (q (q (ReplayFast.packedGroup 6 0xb341208035003e00ec13f409d8026005404d82cd0a8a027405d8292813b19dc04e40bb8e560ae423e409d84822254395409b8026050c00a85450b9e13a4293821902561b1a01ac0150a8a004c162835d066207341c483910a1a11fc28d840f07a5005600f82b28027004c0d384e90b9e0054009809b003e06340d4809b013a028c1138273094a02646df8bc3006a2e9a04ec24f049a00ea04dc5450b6204843e28297033a02ec04e809b03c20904278810d027e192205dc52702aa177200ac013034e004c0d481070b9e02ec00f82af0432004c27481210f8a00540a8815502ba094413d8e1b0db20a2414886a905aa0e1424b86030e15057610c815102aa1f142d885cb0c2e01ec0ae82f10d7a0d220aec12102ba01420aac5a31c5208a20a8c141031e097a00ac01f03a207840f68015070a13cc11086df04f502ee00981a9017504ae2d18368817702ec083c01f056d02ee00984e90b9e149c166853f035202ec12082150526199c0b840bb803e0abc090820901760a0c20b81d1070a0944358813d02aa1752009c013036621ac009817d033208642e586170a3615140d98107110221fc0e48884820f06cc2a2840f059212342e8812b04ae04642788151067e041c44041998a8a0b240d081b30b9e13a429384f50d961b24209843b0d76152407680e90962174c36f820f165103a62a28695059603a2076c241038a066a074c5a30b4203a40a980ec82fb004c0b781e105820b240d98367067e06640be42c185921b2c29f81af02e21c8a13dc64b08ed004e009801f06a102ee300870a8027007c00985cb0a3608641b78125093e04640e780c9019609ec2b2835901760b0428841cf893e046410c85cb0c2e16c41cc84f106e622542ec82f1039e19fc2d54373843208a413e82f30df9049642a831d1055004e2e784e90a4e14fc1b78125087a0c3c24f86b50df2004a092c125003e20aa092c31d10a901660508125072201621b7c01f03e50d46414831d10a509fe55a831d1051041e2a6827f0852041c376434d834e09c213ac7fd04ea18f41f242cb8b2e0b2a197c5cf0e5e007c2f34271907e09c41ef883a84e309c40d9883e865720a418f8812861f10f4335426b84d6038a176c21508f905be0b782ed03e50c2e5558301864223920b7c2a702dd0bde180835c82f32aa44cd86a5089105be176816f11720bb42e7801f02f10bbe47b831f13a90bb60d9886285c7135c2f741cf89ce073a0a2c02d0289025600f80948277139c09d411988a6046211ec3f70a5d013e168804e839f0bdc0e7417f82fe08f216cc68b0d21075e0ab81d685af16ec29a42d5826a016435542a186a217c214dc35d0a1a11f20b6c0c705361542022c16d008a0a840d482b2858f19044df42b795560ad618e89ba85671abc55642af9b620c7436a42a1808a05b40f9428b85160c842f1428b8eae0c7c39341f383e6214212dc7810271095e32b8af482c712540b1422588a2125427d421f8c221c2a104c5bb0b721a841764205955607ce18e882683d7050c24c815e82c71144198835d02c6078e1c6813881db052c0b24045834e03b402281e3034206cc10b8198825707cc57c40ed834e217a022c1a70089006600c812b0e69011602281b3055e173c1f7816d008a06cc16a80ec808b069c022851303660d9c19f817d90ce2c4430a8b1682770bcc386407387c200c42d483ad091501160d381e30b9e01cc2a18299008a0a4c34281c504a214b42a1829303d6138c0b8407380e6078c10281b3039a13d42e986df0446219c588885d079e2c3a039c16d041208142e7807281db26cc18f881480e7148429d821f00e603b40ab813b02f9087e0ae807380e60caa10bc451092a17340a1868c841314ec31082d8840b173c42f804103660d9c19f8b2b160e1854597415182a20942076c94701d9071e0a18499038d07ce2478b5083d70a8414c41e39072069c15b411b8caa046c40741ab91c6123c47441a5931e0c7c45f419990c2123c42d403584b600d20c6c64d063a131a075c0eb0bfd05b6394816c81db03b43a285fe82b310f40ac416d854e05b20bec15b0a7614b20b6c0dd0b9e05b20b7c321106905b600f874e80ef01dc2c641618abe21aa091c01f1026214c190886881ef0094014845a80ef0acc57182b300ed03be08a8123006101de15a89448067007c0be85d706e900be24e8e0c803f00bc019807701de03dc00f412d824e21ca00fc01f10e6007c1ef888281ef384c01740ef8b8e0ba418a814f1c1900ce708802e803f007c1a6802e803f007c197802e803f007c28d803280ef09041534033805e157c00f80330a7a00bc709820501de039c03b82d701ed039e05280e701ed03be01780799c2621aa019c02f0abe00bc709885e803f00bc2af801f005e0ba4709803301620f440f180ee806700bc1028563025a123417480dd0b6601e42e683b30d02050c0b684870ea20b7c10a8365006200cc163407981ba00bc0968e1310da13d40b081d10c9a1a7403c846306160d04426416d85d204540d5813f0c2e08fc0af412d805e157c0964161854e00ba096c02f1c2600bc09683d10162078c17480ee825b00bc17480dd025a086412a412d81ba2134429887110ea1cfc1a086451111041e215837c81ef133422140ef89361bbc0b785e4813f03bc2f2835a80ef10f41fe85e907e9) (ReplayFast.packedGroup 6 0xc595401b8a9e006a02cc51d009f000c021c0111659006e169860a8007000c0d98003093e013c0d480430d3e006c10a810d059a0784009825102ae200a027c003009e010c274880b039e149a027c003008613a40d4804f00a3202c293404f893e1a7c04d810480870044001880b003306a4434401383c2085420880d280070044001874b1105000e0d380030032004a01ac12109421ae434f805103c2099431c4019824216c40ce80a302f615142ee82cb009e38a44494003834e004c001801100b225a2001c0130b6212b40088013006a000c22a85a90b36007c09085b109d2010c09e8019042a054a021c5a90b42166c131809c803317cc00c82ce8007007c0e88e05097e048414b85b109d204d435c8689070a038c20484f300561a9c6db86e707a60d241268002806b060c03e803501a60b3a01ace050086146c02c8409003e048409a8385006a017c37686e680fb048403d839100f9034e10a809d84fa18a42ea404380b20274021405989421ae434f821502a209f40c18358808713a4293403593da1c2c4f2874d026d004e00884ab162900460088017004e004c2e784e9006a080c02182a7051606b40b784190a5d010e0218035034e13a40098011002e009c10182a70275010e27480130022005c013803504060a2c1c380d2806b010c0d98034808700d40d38042806b13a40098011002e009c00f8207026613fc02c803503990166045849f003e158404781a902de1064202827700b2123c2aa879e8267004400f812b8a021d82008c01101ba00440d9812b026604ee40a831f105504de2a98362826704ac008804386be089c021412b834e004202fc6a909da06d4109401180be004c274812b0d02007c008412b89d2017c04a83510352017c274809502470ad455a409b85e60bb204ac095039a0e9c179821b08f9025617b804880bf017c04a8e130136214a083c3210355026e04a805f1c26007c04d40d381a60c8455a40d3803e23aa04ac55f00bf017c261805f0026063404a82090ba61b64354810701a6267a083c18d063a26ac18e82090ba61b5c34d82c713721ce42f0409580be041c4cf8095031a004c49f81db05062aea083c51b031a09ec36f85fb00260c7423d85e112320c342a6870a81a70b1c352893e812b16dc349405f80be034c04a8013020e043629e85b1093e10f408c86b5042206c41fa841f0c5a0a1a02fc05f0026034c04a85cf09d2041c2938105893e1a7c10a82f3023216c41b986c7028204140aa810d1bea0d62086c62b042a0bcc36385cb02da0b7c6f64107824a034e06981a90da1034e06981a9055e004c113851b0412174c36c86a9021a041c1ce8ace820f0abc10485d30dbe088c36c86a902f2041c4d389a10646135c1d082d70cbe14141558e410375043618e81a9055e08242e986d70d36043418e81a9055e0e14358844d135a27244ea870908e904362e986d90d52120c4ea40d380be06a415781a901a5041e0ed894081a702542d880d3020e13cc1ce83850d620434053c0a7159d04362d48dbd045205042568358820f025400981d1013a13a41ee40d384421b7c2e985bb15860c744e440a7863a275204ec1210b96027410c83910c2e117409d81831039025605380d31c260252069c0a715560c744d840a7802613a4053849f01a6007c1c381270ce604f2069c0a7002613a40d4816f0352127c1358139027a16a422984810382070c13e85d5067a18a2053c55f0565027610c85cb02421ac409e85a902a5026e1908812812b173c091407384ca17aa02cc3b10f4d013e2d185951b7d01261988191042d004e02784e900b2004c1538095076601240d984868027013c0d980590026173c274828b013a130a02cc05901ba01cc04d804f00b214fc15381d11c22049c70982e90b66004c069843d02b2029c2c3828d0605034e06988750b6e0a0c43740d38602193202cc04f0366004c2618013094e16ec145804f09d216c424f809b0732034c0d486e90eca123c13d86d70d36041c0b7843d02321ad410884b303ae0d6402c8099026610d2083c5cf03a20a0c2fb40d38b9e14ba05dc5fd0629013e0278e1302c1029e28586e904a902760a1849506ba14ac14d83ad05e60f4c11284810d59013e0098073013a14fc053804f01361b4416881a1035e10ec17c80d2809f004c03984c30542069c0b780ad009d029e00980730b9e026c053867105a217c407486950a16001a053c0a702de069c36840a78a7e1a2c16882a1035e02b40d38722813b104c145409b89d2173c009852a809f06bc02740738026017e2e784e90a5d0056475831f1051004e2748013002a017c166851b0a7e173c24c81b1035201cc0b782930b260c3c35a81470a7101ce29f8241025611f202fc015036613a42e78527002a004c01ac2190932050c39586771b7a051c1ac40158026005401a85f106aa104c29f86cb028606bc02d843b0d76017c15f83b701da175202dc1af034e14fc16480a7058100d600a801309d2173c29386e504320b242e68143034211f430b8dbd00b6168c2ca82f3006a15142078073026e0a4a039c52703da13c403983ad057e08f201ac4e90b9e149c0d080350f92173c29381a1006a0e5c0d3821908fa0bcc2ca85a30286016c2e6861702de07b42788073075a06bc20187c2806b0d7419883af0989005604d809d002a)) (q (ReplayFast.packedGroup 6 0x6e2e38dfd0032004c250810c8033069c00c4015802a21ca00cc86b00261d2c09d8882802700640d480190022004c017801b0026006421b8003013612f4091402f8a2e150c24c809b005d006e0d980198022004c00d801903de011401a80a30136014201ac01b0022004c00c81ef008a00d428b816304fd00d60f782c909de028401a803704a2026c19d80d2806b111c2e682150c8605c200cc0350031006e009801b0a2e148c0b18b2c80a302e423240378b9a017a00dc0131c1604d2009c0130a42004c00d8525000600dc071860d0e3e123c1d186d70d361ce428d8078806f06cc00985210026149400180a70026004402d8013002217c419f818f0036149421d86fb0a9200dc258891b026100de36580ed01d1006e00985210036004c29280030352221a00dc01b0a42004a00dc0130a4a04d2009c227002209cc02881ef0a2e018c0d98013008a0824170818d0ba61b6436f86d70d6e088c2fd8db70232046c01b821f0252152c281833900360184193411b80220144031801303de011417081b308f50466031801100a207bc009804505c206cc2f040378022018c0d980510a2e004c10481ef008a0b840c685d30dbe088c01b82c680270044031880b00a2004c4f58b410366202c57185171702150c0f7849f04b62e1c1ca838d09b604bc1e987db04a609945c686f7025a2a72009c0630366202c028851700262c844058b4510162bbc59b840d157e2cf403e86ce8027004403181b3101601442a181ef093e046412d8395025e004c199886880c7046c09b801100a2018c0f78045165900de1da803702cd018e08d8137094a12c402885170ac6062c6448062826f046c008805103de0b840228b148237148c028c11b00a2202c0d980030cf6000c58c413180062d8a091c1371661046e0018b0d00a301440d4803480a300d40d9880b00a2000c307809580062cc2028c011006a06cc0e78051006b000c04a81a7006a029a03cc60716e900d60088095006a01e2071c61316a5029e1ea8b60812b000c43d407b871e046a00cc0031619004604a81a9014e00640f980110006029c00c80e3024a173c02080a70032038c0088003024a025421e807a8023006405380e30d1602540d480a70032038c2e78003024a0254195849f071e1a7c3c1852d05e6086c00840e3812a06a407180a700320254091816f03ea0794102812f893e1bfc16781e28247038c0538019012a0d4408cc49f0231038e07180030032029c30740198032038e0d480948033029c00c809510161a8a03dc53b03620fd418b807b04c2233203dc1b10a760fd418b8621119900be0e38145097a050c24c85af026207ac03d803106ca0dc401740d38a8201ec018838b005f09340ad40198032025406985230e1d006604a802f01a6127c08c801881a702540d4800301a62cc4405809481a7000c04a802f110d029e0d98095814e02544d6831d154a069c42e40a7812a034c57b409581a6000c0538123012a04fc09780410282038c00a4141824602540a380a7028204fa0a3c48f0ebe1b520a0c003025e144c1778003025e144c0a385d30dae1a6c0a0831f13ba1ce44e44141800604bc28981470ba61b5c34d88f30e7223fa09fc8fb063e276204ac13f0a420254001813f02462d8c28d8153168d04fe09180a700062d7c28b813f039a2caa09fcb710a2e2d945a6848f1c2e1b5c34d8738824b0a8c190831f1349048e06980a716de000c5b080411105038e2898162814f034c053822701c619c40d3813a81c7029c11380d302a219c2053c0d3014e04fc33840a78006050405380e307aa145c0e6812281c70eac05380950a2e073204ac003012a2c92053c0030282038c1ea82af04f604940ac8517055e082415b863302aa029a0acc6db15ad055636b8db70dbe17ec111801b0a9e0fa432286350f521eb45618a7b085e10b40c4834702a9049609282b281c7038c1d541559d0e0b5c283895909ba0832071c0e30a2e05040aa81a710c505560a3854102320e3c170848d0c4607d42e982cf0dbe1ac4111887710fa00dc43f41538b76123c2e986d70d361ce45ae414181a6000c5b0815102a6000c5b0851716e62b544b4800316c22d9c2a7830d0d8236dc0a041538a2e0734596415181a6069c44141478b7616e45a4414196e6102431a851716cd04fe0d38814824b15041c7862305c207d416786b1024904de1d48ab6826b000c5b0411982321cf4389836a81c7000c0d3887a81a7034c071874b021b0434475412d85ca0d0419640d38b8e000c2918e1f164901e60018b2480d3034c03485328023052c36340038006384c03c8011025a3844001c1350352004403c8831026a06a4008800300f219bc0d98135826a01e40018670826b069c008888300f3202c09b8079026904de2af81358e9604d443581a7021904d600188ea8267171c28c80bb9bfa053c17480ba821b2ad418d89ba820b010c1ce40e3834e171c70f886a81a701a4657409d813a11641838ca4813b08d411582391961017e17a87ea80b31b0c376801a800701640018011101606a438b405980061f543a5800300221fda021c6a70d5236dc361801a80070044021800310161c3a027c2430619010e02180030755010e001804f0a4a010a027c04f1c160164001805f15d22ad45938b1b165e0b8c03ec223048a1bc4362801a80bf) (ReplayFast.packedGroup 6 0xac012869f00fd019e0018a08809b08b4033804c8123000c6d5408f80060cba046c0030b1d015e02b839a8117106c37c40238a4a008a03dc003144101e6017874b131d01de0e9802e80df000c0d2406d80060d340cb40698006263a031c05f000622fa02fc003141a0c6c4c7405d886601043ad4053827200ba023c4a1005d009e13388a3111a076c4604021835200ba000c11f00022042009c58104d1000602f806d008e0004031805f07ce008408a814b023e026406a802700a632e411c80131a81014e04c822b046632b4009c58500261772013c0f100a608ac1198cad19460db446180271921014e0788d65197234cc68c80df00ba02140c081df0d06230c0e58d68804f060404282a90466338c64d8cdd080e03f406d8e6c804335641198cc88003018c18c80b107a2164408080010aae0a14062802701b100061e880b100a6018c17585d900be0f9c0348d711aa60aa403788b5118e0d140ab814b0f9e32fc68f800101be035c6ba80211a0501be02f83d100db055c26f406987a20bac034822f0f9e2042034c3d100c6164419482fb00be35641b0829f00d2173c036806300be356468c8185069619b4118832480db064c1bb80fe80d30bac184874e80cb29d4536854b14e50106020843280a3155c0284063831e0d6a02fc19f0cb205da02cc60b097615c2020c54f0a9a240a01dc5ad095900c613a803b015a11e2017c003147500b60d380a30a860104016860504b200bc1c5805f02f6018c0f7803102d2194c23c805904b9018e051817b03ee033c3cd816904f1017e02c8543008200b412c838b005e044c0d481a700be018600181968083047c1c9402d834e00b4020852300c2147c20e40418006069c0d4804109b200b4030807b0c9d018627c837e805b06a40d380a30b5e00b41c584e10586195420a81ef00c609b4030803680c706740d4859712de1a5c6fe867080c3069c291863f0862107202fc1a70062148c20e40598a3e010200dc0030035015627c839680a30bac04f4015802a0152027c4eb09a1008e01181a7000620da011c051004600fc02780030186000c502404f807e000c5028003063622dc291851d1442288c51485bd09ae0414021805909060bf41c286cd089a197450d40238006287c0018a0500a2007c45b82bb08d6289c251843f145216d42e185291446017c2a78929009e016419f80230ed1017e0fc858a80b7170c294405180062892026c0031439012627b83a507960efc6544045800622da01fc003130d00c60fd81e7006100de0018380806b024c40e402f811602441fc4029800609c2013c1a901261f02011c23706a5006e52f81a91091006614c82a501e9005e2848400802b15b40324013851e0b6a008c651118d001e2658186800b106c2b34003800e024406480030bb200141ac80dd000e032400185d9012200141ac85970b42022c04680110286382c0d9868d0d2e0052008c0070192000c2ec8091000a0d6401480c1002e00fc06580c909920244046806c8007001c00880130006121c1d94003800e004400f80130036202c001801905d2008c01380f70579009e00880071c26006c405802708321c12013c01f0a59008e0098011003e001c001801b101600641c38127093e13e409e401b800e00440098e130925006639987b106421ffa009c0dd0023001c00880131016006427f87dc8033001c405800300320fec0d4800703e61c5a009c011000e000c009801b0046147c013401b800e149400185210031004e00880070006006c01180270a2a001c00180110036008c0608017007e023c00985430529009e14584d480471d8c399831b0f61006e003801b0a4604ac3fb40198ec61ec418e87fe802b00a40d98049002900460d981a7005e006428a801100520052008c007002200ba00cc029000e032c06480c1095e008c0a181b30baa131400c4023800e00bc0148017004e008c209851f03fe00d420c80450fa100d6014802f000e032c06480c1095e005c013841303fe00d428f8041002900d628f800701960324060801707f60114264803f0e7610240344023836600a42968007005e00a40608017007e008c009402f8052001c00187630e660c7c3ff85c7087e1f9a014c1b3000e006c290801109b22c0a00dc00700061f9a00cc029004a005c01384cf076d004e06080cb019212bc00b80270e620b740ff809c80230fec3e6400780220ba40038019006a16842ec811101ba0ecc340821b1c1e03bc1d683b6800f00640038513005d001e00d80130022007c017803705b6006470980350a2a001c2ec85cb05d21b1c188814d0ea201340374007854e049c00f82db0a1608fc0038097062601dc0a78051013100d6008802f08c20a9a017c0110036000c709812710d900660088e130022006400f80dd005e0c2c017803510e500be00881270035006600c85410036004401781fd03d200d401b801f01de0e2c296805b01ce0d3a02dc0110416006a028c1070c9900de0fc82a6806b004400d801f0b8e02ec153402f854e004200dce110021006600880190026007c0018e11024e23b400d832110ad006e0088e11024e025200cc0110032007c7088133054d0066008801f0a51004e06e80118032202c009801b0dc6000c00c880b0026006c0178011093e0dec16c402f824a1a3a00dc1b30033004c00d80190ce1))) (q (q (ReplayFast.packedGroup 6 0x291a009ce0b0041004608180130041000601080390022008406e8003008a10dc251843f0b3a170c011845f06ae002400f851f09f200ac00b81110082000466580331af900ae0158031198a00cc6c0403180aa015c664402b9af6330c01a8d76803f008421f80090b2e00c400f802b003a2392020c01f00820144483404581f60082008c02301ba000c00f8010804700841e882eb0006037470481150c4a1f1a010c04500da018401081210012007c184857b023a008a030c1a900c101b60d3804480430084022406b83a63814022405f80be32340148d0880bf016c01a8c8e80bb017469c8029193d017602d8035194100361dc800c80b70efc0064059885e003202bc3bd001901561dd800c80a70e840064001803e0002028c4fd00b9013e148803a809b000c53040478086120a022c0030089008e01188e6808b2124011c003004500fe30d800c807b000c505401d803a0a1a01dc01d0bb9008e01d805280230024008401d80060074011803b835209c201bc3c5001900d61e1800c80670f24006402987960032013c3c10019008e01181a90039008e2d685b110e500762d8802e8037299c2a78a64801b00340048023008900660018a4c800b001407c400d80060332004c00d00360c840048003006a2812006c009000600340188a1a801b002400e803e801300340d480030032002401388248033009c1138019006d009e0068027003606a40144027801a000c21f80310b8628fc113800d08be10fc2ce85970062128c21b80dd0006009c1cf83a100660d5c0268df100ae12dc02a4033887e167418480dd0006381c01986270cc60cdc19e4027801a00c421b8003004e28e2019c43f0b3a04440b9816a804f003422f843f0b86000c019800d087e170c2ce84a3086e037401d8227000600f41ed8573017a044400084b5004d00f600684a3044e00f411d82390466013c6a88d3f012e161427c802a807b00c406e8227000632d4117822b197a32a401e80f100a100f61ab824b198900ee001803b01ba023c53b8031148d00ee001801d132d00e6018802e806b037400c400d844e00d401c80dd001900e601a800300360c84506403580d600bc02f80319c3e049c140401d803a002618d800300120bec1138063087e166c251803100ce0dac50340318636000c00482fb044e018c21b8a0b087e170c508844f0b3a283c0338149021e05cc0d181d905ca16244f7401d844e023417d8018802712840094019803a006400181ad002621240d68003063e209200ec01900260072016cd4f05fe344a00cc00700320076113800c8033007418f8003003100760018069093e262a00cc49f14890036001806f14bd002e25a8a488013004c003c4a3008d00160018007000a0c741908755003e1c92003c00700060d34002c05900b601b40d4803b00061dac3c780050f5a0d5c042808901060d0469b81751a09001e001876e800b001c00480050106021c001835702ea33da004c09900061dbc1a0876a800f01cc002c005006a001c04380851a6a1fec3f6854d0aa61fc428c803c800f00142d68421037a167c07285dd07d602a400e8186800b00c403d8007066a020c044808719f600ec0028d050ea20652002c089000e020c03d80091a1a001403c8d0b0bbe2c5a004c07700f6020c044800700760cd438d8d050e3a339c03c8d0b012211cc6838401010602240058009016602d427e850f19ea077401c400580620224003808300f600ec19a871d19ce01e46858bbf005a151437583f90586225468280811a1a00140068091037e11cc683400d8b8613f4044808319ce2efc2d680ab016e119c0e9800d19ea143c2ad826f0031020603d80890106001c01d88951a0a01e404a8d0a806300ec03d8007066a0224041808719f60344343400780f200ec03d809b012606f40418087176e020438d8cf7000e1bac0184007810e020c0de871d19ca33fc5db83d9000e1d042398090812701ec0de803b0e3601ec03c80930ff5026e01d8669033a0d64039807900f602140418cef19e233ac2ef809980061e3a04ac5df0ff501e60c8803b00f615e46f285ad0112020c5df8335021217d42d5807900ee130203cc0830112021c67d842708461bd403c803c807700ec3e540938106021c6808cff0bbe33da048c7a50fc60d043c8407985ce01e467a407b81461f2a003c71d07b216b42e2855b0916001c068810a80f3000c05740738c8e1a1a036c06d00e6128c00940738e2a06b4036c7f500d7011c009405b80061e2a02cc0030e01014e001834d00a6007c04840538b9e01b2025c0730125012609e804b0af9004e06e8013036601e2013c02707920f1466f40279b2e0f2c66940139bfa166c02982fb1bfa165c32c83770026009c292851f01d615cc03d81b308e20804225857f03aa0122013c0591c1a009a009c0591c1a004c013c1b314b9004e6fe859708e20ddc32c85731c1a149407584e905f637f42cb85ad0402009c0bb8013013a01141368048802737f42cb801280b338340d9805900b600ba02cc06b013602641c280951c1a148c0d9854f14ae120c35386a91b6e1b0c02c406b8ad601aa012c0250439026e70681b314c102666fe859b00a706cc029409788de14dc1e483c31ab5025670686590366296203fcc9b19c211cc66b405b8956387c2cd836b107100ae02d843e804b) (ReplayFast.packedGroup 5 0x29b4037815f004a01641a1812102fe1894651400580ee011400683ff018e019c03c8005001e10ac01b80290006020c00f8039008206a4045859b0b2e059409c82b1004a055c3128035192e336c02e82ad02fe036c070805f197a013c052400f801a019420d8079037201dc022806b0006020c00f800f002a361400c8a510a9e2952007c003001a019420d8079037201dc022806b001e294453a84b500da368a007c003001a019420d8079037201dc022806b00ce003c0058a4b00c212d400d8da28017000c035807700160d84037803d096a0a72005c00300d601dc2ba86c30d52002c020859b02720e1424183f114d1002e3608db7001618d452c400f8006013421c8a36800b01dc022800d00f2001403281b9082a367c2548d98800b01dc0228003001a007c0418d8100d60ffc00781a90242057c1278247097e0012007c003003e34b40418d8107fe0204010808b0b36368440182ad02ae045c66b862501be05fc69d400d80f200cc00681a30042166c2cb813900d61324124803b01e5003603b8033008a01ac007800300ce01e4000863f1bbe01940068d9f00c62922006c01f008a01ac013800d005601a403f8157049a018c016401f80d601c200bc00d00a600aa009c017003d003e001806700ee01e40078065006e004c23380170072068c26482488073013452e805114ae011c52c4013806e004c015c03d00322944525848300862952007c00300ce01dc03c863f005600842cd800f14a2292c01c8139003d00e600c842b070a01d432d854b16b5003e03c863f0042165c2cd8077001e000c033807b002f00e400b407b827200ee1f6803a800b367c6b08d2d1ae634440c482a901c2001201ac03500f600a402d8cc4806b331c6bf80351b1101ee66480271b0101ce039807700f60c12031c4b5009900460088062804310fc01040838022198a040c011036d01f6008848480f7146401040798a4a008201ec011007901de28e802080e71454010406f80222842033c52300410196008800100ca019c0d4806280cf0024001881080cb0084033851d000629b40108067002e128428e85230a4a000c5338a75009a10fc2cd8139070a019403a406780421494001851d00ce01bc017806b14ba002c14e406f8042149428e80670006128c0d484d309660a74423406d83e229ba033c00300ce06a4421406780062962030c00314c501460088a0c800f001c010404580d615cc05f40418bda0082019c0170066008e00180228067008401980030a46149428e80398022019c5218a3f147a014c26b807d0ab900ce00f802e805710dc0104023801222ea00fc021000610dc51c40178006)) (q (ReplayFast.packedGroup 3 0x22005c00906d6008a004c00911710016001800b000a00ba005c00500ce01dc03c8012800b001403b804500d60034065806700f2000c041801f0016003c0ab804902ca04f42cd8385008200ac04084bf00a60054025807c8017000c00f800d0106001403b804500d6019c03c802700ae019401581b900a600540308a6b001629b2007c003003e0014035806700ee01e40078c9b00b60154032802b037211a464e400f8006007c0068083000a01dc022806b00ce01e400780650372005c0158a51149629540058030802f11b403f400f8006007c0068083000a01dc022806b07fe019c03c842b00b6005c01f803514d6) (ReplayFast.packedGroup 0 0xe01cc00280010022001400180210b36165c0058529003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27715 : (runProg 6 (evenMask 217) (s27715,get4 s27715 0) p27715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h45 h46 h64 h76 h80 h87 h94 h100 h109 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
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
  have u48 := (R u62 (R u46 (R u45 Z2351 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2354 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2356 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2358 45) 46) 62)
  have good : Claims4 f s27715 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4693 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z912,(R Z5429 u27 27),Z912,Z912⟩,⟨(R u7 Z1981 7),Z6260,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3351⟩,⟨⟨Z194,(R (R Z5039 u14 14) u48 48),Z194,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5528 u100 100) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2236,Z6672,Z2236,Z2236⟩,Z3645⟩,⟨⟨(R u65 Z418 65),Z5181,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5708 u38 38) u42 42),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2634 u52 52),Z6981,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4063 u14 14) u27 27)⟩,⟨⟨(R u7 Z719 7),(R Z5311 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2917 116),Z7778,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4354 u27 27) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4931 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R (R Z5448 u27 27) u100 100),Z967,Z967⟩,⟨(R u71 Z2019 71),Z6400,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3415⟩,⟨⟨Z292,(R Z5072 u127 127),Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z5586 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2284 76),Z6774,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3739⟩,⟨⟨(R u76 Z479 76),(R Z5204 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1412 28),(R Z5759 u42 42),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u116 Z2705 116),Z7258,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z4128⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z5343,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1773,Z6004,Z1773,Z1773⟩,⟨(R u121 Z2959 121),Z7829,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4432 u42 42)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4960 u14 14) u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1000 116),(R (R (R Z5469 u27 27) u42 42) u117 117),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2072,Z6476,Z2072,Z2072⟩,Z3521⟩,⟨⟨(R u71 Z318 71),(R Z5096 u27 27),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,(R (R Z5616 u42 42) u127 127),Z1205,Z1205⟩,⟨(R Z2449 u109 109),Z6838,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3826⟩,⟨⟨(R u76 Z525 76),(R Z5240 u48 48),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1557,(R Z5786 u42 42),Z1557,Z1557⟩,⟨(R u126 Z2815 126),Z7497,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4204⟩,⟨⟨(R u65 Z840 65),(R (R Z5378 u42 42) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,Z6084,Z1825,Z1825⟩,(R u57 Z3032 57),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5003 u14 14) u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R (R (R Z5493 u27 27) u48 48) u127 127),Z1047,Z1047⟩,⟨Z2186,Z6588,Z2186,Z2186⟩,Z3583⟩,⟨⟨(R u7 Z344 7),Z5125,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1233 u87 87),(R (R Z5649 u117 117) u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u121 Z2541 121),Z6878,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3864⟩,⟨⟨Z599,(R Z5281 u117 117),Z599,Z599⟩,⟨(R u28 Z1611 28),(R Z5841 u48 48),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7614,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4288 u48 48)⟩,⟨⟨Z891,Z5406,Z891,Z891⟩,⟨(R (R Z1923 u109 109) u117 117),Z6180,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R (R Z3232 u61 61) u64 64),Z4603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4706 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z916,(R (R Z5433 u27 27) u42 42),Z916,Z916⟩,⟨(R u7 Z1990 7),Z6276,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5047 u14 14) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R Z5541 u38 38) u127 127),Z1106,Z1106⟩,⟨Z2240,Z6700,Z2240,Z2240⟩,Z3656⟩,⟨⟨(R u65 Z430 65),(R Z5187 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5716 u38 38) u42 42) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u116 Z2645 116),Z7017,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4093 u14 14) u48 48)⟩,⟨⟨(R u7 Z725 7),(R (R Z5316 u27 27) u38 38),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R (R Z5870 u117 117) u127 127),Z1743,Z1743⟩,⟨(R u57 Z2939 57),Z7787,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4362 u27 27)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4942 u14 14) u42 42),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R (R Z5453 u27 27) u100 100) u127 127),Z971,Z971⟩,⟨Z2024,Z6420,Z2024,Z2024⟩,Z3427⟩,⟨⟨Z296,(R Z5078 u42 42),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5593 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 (R u45 Z2297 45) 46),Z6799,(R u46 (R u45 Z2297 45) 46),(R u46 (R u45 Z2297 45) 46)⟩,Z3776⟩,⟨⟨Z483,(R (R Z5210 u27 27) u100 100),Z483,Z483⟩,⟨Z1447,(R (R (R Z5770 u42 42) u48 48) u117 117),Z1447,Z1447⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7267,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,(R Z4142 u100 100)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5348 u117 117),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1790,Z6016,Z1790,Z1790⟩,(R u121 Z2963 121),(R Z4441 u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4964 u14 14) u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R (R Z5474 u27 27) u48 48),Z1008,Z1008⟩,⟨(R Z2081 u100 100),Z6500,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3528⟩,⟨⟨(R u71 Z324 71),(R Z5103 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1219,(R Z5621 u117 117),Z1219,Z1219⟩,⟨(R (R Z2453 u109 109) u127 127),Z6852,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3830⟩,⟨⟨Z545,(R Z5249 u100 100),Z545,Z545⟩,⟨Z1569,(R Z5797 u48 48),Z1569,Z1569⟩,⟨Z2825,Z7547,Z2825,Z2825⟩,Z4244⟩,⟨⟨(R u65 Z853 65),(R Z5383 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z6100,Z1833,Z1833⟩,(R u121 Z3058 121),(R (R Z4516 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5010 u14 14) u38 38),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1071 u87 87) u117 117),(R (R Z5499 u27 27) u117 117),(R (R Z1071 u87 87) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨Z2194,Z6608,Z2194,Z2194⟩,Z3596⟩,⟨⟨(R u71 Z364 71),(R Z5148 u42 42),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5665 u42 42) u48 48) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2560,Z6920,Z2560,Z2560⟩,Z3880⟩,⟨⟨Z631,(R Z5296 u48 48),Z631,Z631⟩,⟨Z1659,(R (R Z5846 u48 48) u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7629,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4313 u27 27)⟩,⟨⟨Z899,(R (R Z5414 u117 117) u127 127),Z899,Z899⟩,⟨Z1957,Z6200,Z1957,Z1957⟩,Z3318,(R Z4654 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4906 u14 14) u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z942 u27 27),(R Z5438 u27 27),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1996 7),Z6352,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3378⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5061 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,Z5578,Z1118,Z1118⟩,⟨Z2269,Z6727,Z2269,Z2269⟩,Z3689⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z5191 u127 127),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R Z1389 u92 92),(R (R (R Z5734 u38 38) u48 48) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2665,Z7154,Z2665,Z2665⟩,(R (R Z4108 u14 14) u117 117)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5321 u27 27),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u121 Z2950 121),Z7798,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4387⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4950 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R (R Z5459 u27 27) u38 38),Z976,Z976⟩,⟨(R (R Z2052 u38 38) u48 48),Z6436,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3488⟩,⟨⟨(R u7 Z305 7),(R Z5084 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1186,(R Z5606 u38 38),Z1186,Z1186⟩,⟨(R (R u45 Z2321 45) u61 61),Z6807,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3787⟩,⟨⟨Z491,(R (R Z5218 u27 27) u117 117),Z491,Z491⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5777 u42 42),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2735,Z7291,Z2735,Z2735⟩,(R Z4164 u48 48)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5363 u38 38) u42 42),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1813 u100 100),Z6040,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 (R u121 Z2997 121) 126),Z4448⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4980 u14 14) u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1017 u92 92),(R Z5478 u27 27),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2112 121),Z6516,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3546⟩,⟨⟨(R u71 Z331 71),(R Z5114 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1223,(R (R Z5634 u48 48) u117 117),Z1223,Z1223⟩,⟨(R u80 Z2498 80),Z6859,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3839⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5261 u38 38) u48 48),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1580,(R (R Z5801 u48 48) u127 127),Z1580,Z1580⟩,⟨Z2833,Z7581,Z2833,Z2833⟩,(R Z4252 u127 127)⟩,⟨⟨Z864,(R Z5389 u127 127),Z864,Z864⟩,⟨(R u45 Z1885 45),Z6124,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u28 Z3081 28),(R Z4548 u38 38)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5018 u14 14) u42 42),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5504 u27 27) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2202,Z6628,Z2202,Z2202⟩,Z3613⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5155 u42 42),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1274 121),(R (R (R Z5671 u42 42) u100 100) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6931,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3884⟩,⟨⟨(R Z651 u109 109),(R Z5303 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5851 u48 48) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7701,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4320 u27 27)⟩,⟨⟨Z904,(R (R Z5419 u27 27) u100 100),Z904,Z904⟩,⟨Z1966,Z6216,Z1966,Z1966⟩,Z3322,(R Z4663 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4925 u14 14) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R (R (R Z5443 u27 27) u38 38) u100 100),Z952,Z952⟩,⟨(R u71 Z2012 71),Z6376,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3386⟩,⟨⟨(R Z270 u38 38),Z5068,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1128 u94 94),(R Z5582 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2275 76),Z6759,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3696⟩,⟨⟨Z472,(R Z5198 u42 42),Z472,Z472⟩,⟨Z1393,(R Z5741 u38 38),Z1393,Z1393⟩,⟨(R u116 Z2697 116),Z7223,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z4120 u14 14) u127 127)⟩,⟨⟨(R u71 Z748 71),Z5338,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u100 100),Z5980,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2955 121),Z7819,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4955 u14 14) u27 27) u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z984 28),(R (R Z5464 u27 27) u42 42),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2058,Z6460,Z2058,Z2058⟩,Z3503⟩,⟨⟨(R u7 Z311 7),(R (R Z5091 u27 27) u38 38),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1198,(R Z5612 u42 42),Z1198,Z1198⟩,⟨Z2418,Z6814,Z2418,Z2418⟩,Z3805⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5231 u117 117),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1496 u94 94),(R (R Z5782 u42 42) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7378,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4176 u117 117)⟩,⟨⟨Z811,(R Z5373 u42 42),Z811,Z811⟩,⟨Z1819,Z6060,Z1819,Z1819⟩,(R u57 Z3020 57),Z4464⟩⟩,⟨⟨⟨Z87,(R Z4989 u14 14),Z87,Z87⟩,⟨Z1038,(R (R Z5489 u27 27) u48 48),Z1038,Z1038⟩,⟨(R u121 Z2125 121),Z6572,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3563⟩,⟨⟨(R u7 Z337 7),Z5118,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u87 87),Z5638,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u57 Z2512 57),Z6866,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5271 u42 42),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5811 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2842,Z7601,Z2842,Z2842⟩,(R Z4268 u100 100)⟩,⟨⟨Z879,(R Z5400 u48 48),Z879,Z879⟩,⟨(R Z1919 u109 109),Z6152,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4570 u42 42)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5025 u14 14) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1082,(R Z5511 u42 42),Z1082,Z1082⟩,⟨Z2220,Z6652,Z2220,Z2220⟩,Z3620⟩,⟨⟨(R u1 Z389 1),(R (R Z5174 u48 48) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5692 u48 48) u100 100) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u116 Z2602 116),Z6975,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4050 u14 14)⟩,⟨⟨(R u80 Z689 80),(R Z5307 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1698 65),(R Z5862 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2910 116),Z7771,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4336 u27 27)⟩,⟨⟨Z908,(R (R Z5424 u27 27) u48 48),Z908,Z908⟩,⟨(R Z1974 u110 110),Z6240,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3328,(R (R Z4670 u48 48) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4695 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,(R (R Z5430 u27 27) u127 127),Z913,Z913⟩,⟨(R u7 Z1984 7),Z6264,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3352⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5040 u14 14) u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5531 u100 100) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2237,Z6680,Z2237,Z2237⟩,Z3647⟩,⟨⟨(R u65 Z422 65),(R Z5183 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5710 u38 38) u42 42) u48 48),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2635 u52 52),Z6988,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4064 u14 14) u27 27)⟩,⟨⟨(R u7 Z720 7),(R Z5312 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R Z5867 u127 127),Z1706,Z1706⟩,⟨Z2920,Z7779,Z2920,Z2920⟩,(R (R Z4356 u27 27) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4933 u14 14) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u87 87),(R (R Z5449 u27 27) u100 100),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u71 Z2021 71),Z6404,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3422⟩,⟨⟨Z293,(R Z5073 u27 27),Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R Z5588 u42 42) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2287 76),Z6775,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3756⟩,⟨⟨(R u76 Z480 76),(R Z5207 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R (R Z5760 u42 42) u127 127),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u116 Z2707 116),Z7261,(R u116 Z2707 116),(R u116 Z2707 116)⟩,(R Z4130 u27 27)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5345 u48 48),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1787,Z6008,Z1787,Z1787⟩,⟨(R u121 Z2960 121),Z7831,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4434⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4961 u14 14) u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1002,(R (R Z5470 u27 27) u42 42),Z1002,Z1002⟩,⟨Z2076,Z6480,Z2076,Z2076⟩,Z3522⟩,⟨⟨(R u71 Z319 71),(R (R Z5098 u27 27) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,(R Z5618 u48 48),Z1206,Z1206⟩,⟨(R (R Z2450 u109 109) u127 127),Z6848,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3827⟩,⟨⟨(R u76 Z529 76),(R Z5243 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1562,(R (R Z5787 u42 42) u127 127),Z1562,Z1562⟩,⟨(R u126 Z2816 126),Z7498,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4235⟩,⟨⟨(R u65 Z843 65),(R Z5379 u42 42),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z6086,Z1827,Z1827⟩,(R u121 Z3046 121),(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5005 u14 14) u38 38) u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R Z5494 u27 27),Z1049,Z1049⟩,⟨(R Z2187 u110 110),Z6592,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3586⟩,⟨⟨(R u71 Z361 71),(R (R Z5128 u42 42) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,Z5650,Z1235,Z1235⟩,⟨(R u121 Z2542 121),Z6880,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3866⟩,⟨⟨(R u45 Z615 45),Z5283,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5842 u48 48) u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7615,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4292⟩,⟨⟨Z892,(R Z5407 u127 127),Z892,Z892⟩,⟨Z1951,Z6184,Z1951,Z1951⟩,(R (R Z3233 u61 61) u64 64),(R Z4619 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4707 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z5434 u27 27),Z917,Z917⟩,⟨(R u7 Z1992 7),Z6280,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5057,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R (R Z5544 u42 42) u48 48),Z1108,Z1108⟩,⟨Z2241,Z6708,Z2241,Z2241⟩,Z3663⟩,⟨⟨(R u65 Z431 65),(R Z5188 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R (R Z5718 u38 38) u48 48),Z1378,Z1378⟩,⟨(R u116 Z2646 116),Z7024,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4095 u14 14) u48 48)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5317 u27 27) u42 42),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1744,(R (R Z5871 u117 117) u127 127),Z1744,Z1744⟩,⟨(R u57 Z2946 57),Z7790,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4363 u27 27)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4945 u14 14) u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z972 28),(R (R (R Z5454 u27 27) u38 38) u42 42),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2030,Z6424,Z2030,Z2030⟩,Z3428⟩,⟨⟨(R u7 Z302 7),Z5079,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R (R Z5598 u38 38) u42 42),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 (R u45 Z2299 45) 46),Z6801,(R u46 (R u45 Z2299 45) 46),(R u46 (R u45 Z2299 45) 46)⟩,Z3778⟩,⟨⟨Z484,(R (R Z5212 u27 27) u42 42),Z484,Z484⟩,⟨Z1461,(R (R Z5771 u42 42) u48 48),Z1461,Z1461⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7273,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,(R Z4150 u42 42)⟩,⟨⟨(R u80 Z798 80),(R (R Z5353 u42 42) u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1791,Z6020,Z1791,Z1791⟩,(R u121 Z2964 121),(R Z4442 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4965 u14 14) u27 27) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1009 116),(R Z5475 u27 27),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z2082 u100 100),Z6504,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3530⟩,⟨⟨(R u71 Z326 71),Z5110,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1220,(R Z5624 u127 127),Z1220,Z1220⟩,⟨Z2485,Z6855,Z2485,Z2485⟩,Z3833⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5253 u100 100),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1574 u27 27),(R (R Z5798 u48 48) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2826,Z7548,Z2826,Z2826⟩,Z4246⟩,⟨⟨(R u65 Z854 65),Z5384,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,Z6104,Z1836,Z1836⟩,(R u121 Z3059 121),(R (R Z4527 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5014 u14 14) u42 42) u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5500 u27 27),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2196,Z6612,Z2196,Z2196⟩,Z3608⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5150 u42 42) u48 48),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1268 121),(R (R (R Z5668 u42 42) u100 100) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6923,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R Z647 u109 109),(R (R Z5297 u48 48) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1663 1),(R (R Z5847 u48 48) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2878,Z7639,Z2878,Z2878⟩,(R Z4315 u27 27)⟩,⟨⟨Z901,Z5415,Z901,Z901⟩,⟨Z1960,Z6204,Z1960,Z1960⟩,Z3319,(R Z4655 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4911 u14 14) u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z943 u27 27),(R (R Z5439 u27 27) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1997 7),Z6356,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382⟩,⟨⟨Z247,(R Z5063 u42 42),Z247,Z247⟩,⟨(R Z1124 u94 94),Z5579,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2271,Z6751,Z2271,Z2271⟩,Z3690⟩,⟨⟨(R u76 Z467 76),(R Z5193 u27 27),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1390 u92 92),(R (R Z5735 u38 38) u48 48),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u116 Z2693 116),Z7167,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4114 u14 14)⟩,⟨⟨(R u71 Z742 71),(R (R Z5323 u27 27) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z5964,Z1757,Z1757⟩,⟨(R u121 Z2952 121),Z7799,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4394 u48 48)⟩⟩,⟨⟨⟨Z35,(R (R Z4952 u14 14) u27 27),Z35,Z35⟩,⟨(R u28 Z978 28),(R (R (R Z5460 u27 27) u38 38) u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2053 u38 38),Z6440,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3498⟩,⟨⟨(R u7 Z308 7),(R Z5088 u27 27),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1193,(R Z5608 u42 42),Z1193,Z1193⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,Z3789⟩,⟨⟨Z493,(R (R Z5221 u27 27) u127 127),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5779 u42 42) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7328,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4168⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5366 u38 38) u48 48),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1814 u100 100),Z6048,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 (R u121 Z2998 121) 126),Z4450⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4981 u14 14) u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z5479 u27 27),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z6520,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3547⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5115 u100 100),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1224,(R Z5635 u48 48),Z1224,Z1224⟩,⟨(R (R Z2501 u110 110) u128 128),Z6860,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3841⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5266 u38 38),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1582,Z5805,Z1582,Z1582⟩,⟨Z2836,Z7584,Z2836,Z2836⟩,(R Z4254 u27 27)⟩,⟨⟨Z873,(R Z5397 u48 48),Z873,Z873⟩,⟨(R u45 Z1888 45),Z6128,(R u45 Z1888 45),(R u45 Z1888 45)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4562 u42 42) u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5019 u14 14) u42 42),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1076,(R (R (R Z5505 u27 27) u117 117) u127 127),Z1076,Z1076⟩,⟨Z2207,Z6632,Z2207,Z2207⟩,Z3614⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5158 u48 48),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1276 121),(R (R Z5687 u48 48) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6955,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3885⟩,⟨⟨(R u80 Z679 80),Z5304,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1692 65),(R (R Z5852 u48 48) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7714,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4322 u27 27) u100 100)⟩,⟨⟨Z905,(R (R Z5420 u27 27) u38 38),Z905,Z905⟩,⟨Z1969,Z6220,Z1969,Z1969⟩,Z3324,(R Z4666 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4926 u14 14) u38 38),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R (R Z5444 u27 27) u42 42) u100 100),Z958,Z958⟩,⟨(R u71 Z2013 71),Z6380,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3388⟩,⟨⟨Z289,(R Z5069 u117 117),Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5583 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2278 76),Z6760,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3716⟩,⟨⟨Z473,Z5199,Z473,Z473⟩,⟨(R u28 Z1405 28),(R (R Z5754 u42 42) u48 48),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u116 Z2699 116),Z7224,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z4121⟩,⟨⟨(R u71 Z751 71),(R Z5340 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),Z5984,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2956 121),Z7823,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4956 u14 14) u27 27) u42 42),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z987 28),(R (R (R Z5466 u27 27) u42 42) u48 48),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2059,Z6464,Z2059,Z2059⟩,Z3505⟩,⟨⟨(R u7 Z314 7),(R (R Z5092 u27 27) u42 42),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1200,(R (R Z5613 u42 42) u117 117),Z1200,Z1200⟩,⟨Z2420,Z6815,Z2420,Z2420⟩,Z3806⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5234 u127 127),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1497 u94 94),(R (R Z5783 u42 42) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2809 126),Z7379,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4184⟩,⟨⟨(R u1 Z814 1),(R (R Z5375 u42 42) u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,Z6068,Z1820,Z1820⟩,(R u57 Z3021 57),(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4991 u14 14) u38 38) u100 100),Z88,Z88⟩,⟨Z1041,(R (R (R Z5490 u27 27) u48 48) u117 117),Z1041,Z1041⟩,⟨(R Z2131 u109 109),Z6576,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3564⟩,⟨⟨(R u7 Z338 7),(R Z5120 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1230 u87 87),Z5641,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u57 Z2518 57),Z6868,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩,⟨⟨(R u76 Z587 76),(R (R Z5276 u42 42) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5813 u117 117) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2848,Z7605,Z2848,Z2848⟩,(R Z4276 u42 42)⟩,⟨⟨Z882,(R Z5401 u48 48),Z882,Z882⟩,⟨(R Z1920 u117 117),Z6160,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3197 126),(R Z4571 u42 42)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5036 u14 14) u48 48),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1088,(R Z5514 u48 48),Z1088,Z1088⟩,⟨Z2222,Z6656,Z2222,Z2222⟩,Z3633⟩,⟨⟨(R u1 Z392 1),(R Z5175 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5696 u100 100),Z1288,Z1288⟩,⟨Z2611,Z6976,Z2611,Z2611⟩,(R Z4056 u14 14)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5308 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5863 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2911 116),Z7772,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4342 u27 27) u48 48)⟩,⟨⟨Z909,(R Z5425 u27 27),Z909,Z909⟩,⟨(R Z1975 u110 110),Z6244,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3333,(R (R Z4671 u48 48) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4699,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z914,(R (R Z5431 u27 27) u100 100),Z914,Z914⟩,⟨(R u7 Z1986 7),Z6268,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3353⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5041 u14 14) u48 48) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5537 u38 38),Z1103,Z1103⟩,⟨Z2238,Z6688,Z2238,Z2238⟩,Z3649⟩,⟨⟨(R u65 Z424 65),Z5184,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5712 u38 38) u42 42),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2637 u52 52),Z7003,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4080 u14 14) u38 38)⟩,⟨⟨(R u7 Z722 7),(R Z5314 u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R Z5868 u127 127),Z1712,Z1712⟩,⟨(R u116 Z2923 116),Z7781,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4358 u27 27)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4937 u14 14) u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R (R Z5451 u27 27) u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2022 71),Z6408,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3424⟩,⟨⟨Z294,(R Z5076 u100 100),Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5591 u48 48) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2289 u100 100),Z6793,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3763⟩,⟨⟨(R u76 Z481 76),(R Z5208 u27 27),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R (R Z5768 u42 42) u48 48),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R u116 Z2710 116),Z7262,(R u116 Z2710 116),(R u116 Z2710 116)⟩,(R Z4131 u27 27)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5346,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1788,Z6012,Z1788,Z1788⟩,⟨(R u121 Z2961 121),Z7847,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4435⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4962 u14 14) u27 27) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1003 116),(R (R Z5471 u27 27) u42 42),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z2077 u100 100),Z6484,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3524⟩,⟨⟨(R u71 Z320 71),(R Z5100 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1207,Z5619,Z1207,Z1207⟩,⟨(R (R Z2451 u109 109) u127 127),Z6849,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3828⟩,⟨⟨Z535,Z5245,Z535,Z535⟩,⟨Z1563,(R (R Z5788 u42 42) u127 127),Z1563,Z1563⟩,⟨(R u126 Z2818 126),Z7508,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4236⟩,⟨⟨(R u65 Z849 65),(R Z5380 u42 42),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,Z6088,Z1829,Z1829⟩,(R u121 Z3047 121),(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5007 u14 14) u38 38),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R Z5496 u27 27),Z1054,Z1054⟩,⟨(R Z2188 u110 110),Z6600,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3589⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5138 u38 38) u42 42),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1242 57),(R (R (R Z5653 u38 38) u42 42) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2547 121),Z6905,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3868⟩,⟨⟨(R Z620 u14 14),(R Z5284 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u80 Z1640 80),(R Z5844 u48 48),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7623,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z4295⟩,⟨⟨Z894,Z5410,Z894,Z894⟩,⟨Z1954,Z6188,Z1954,Z1954⟩,(R (R Z3234 u61 61) u64 64),(R Z4650 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4709 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u27 27),(R (R Z5436 u27 27) u48 48),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1993 7),Z6284,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5058 u27 27),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5558 u127 127),Z1114,Z1114⟩,⟨Z2242,Z6724,Z2242,Z2242⟩,Z3668⟩,⟨⟨Z436,(R (R Z5189 u117 117) u127 127),Z436,Z436⟩,⟨Z1384,(R (R Z5732 u38 38) u48 48),Z1384,Z1384⟩,⟨(R u116 Z2649 116),Z7026,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4096 u14 14) u48 48)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5318 u27 27),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1746,(R Z5872 u127 127),Z1746,Z1746⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7791,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4366 u27 27) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4946 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R (R Z5455 u27 27) u38 38),Z973,Z973⟩,⟨Z2036,Z6428,Z2036,Z2036⟩,Z3443⟩,⟨⟨(R u7 Z303 7),(R Z5081 u48 48),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),(R (R Z5601 u38 38) u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 (R u45 Z2304 45) 46),Z6802,(R u46 (R u45 Z2304 45) 46),(R u46 (R u45 Z2304 45) 46)⟩,Z3780⟩,⟨⟨Z485,(R (R Z5215 u27 27) u48 48),Z485,Z485⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5772 u42 42) u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7274,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,Z4154⟩,⟨⟨(R u80 Z800 80),(R (R Z5356 u48 48) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1805,Z6028,Z1805,Z1805⟩,(R u126 (R u121 Z2992 121) 126),(R Z4443 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4969 u14 14) u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1012 116),(R Z5476 u27 27),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2083,Z6508,Z2083,Z2083⟩,Z3531⟩,⟨⟨(R u71 Z327 71),(R Z5111 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1221,(R Z5632 u48 48),Z1221,Z1221⟩,⟨(R u80 Z2487 80),Z6856,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3835⟩,⟨⟨(R u76 Z574 76),(R Z5256 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1578 u27 27),(R Z5799 u48 48),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2827,Z7557,Z2827,Z2827⟩,(R Z4249 u127 127)⟩,⟨⟨(R u65 Z856 65),Z5385,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),Z6108,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z3060 121),(R (R Z4528 u38 38) u48 48)⟩⟩,⟨⟨⟨Z141,(R (R Z5015 u14 14) u42 42),Z141,Z141⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5502 u27 27) u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2198,Z6616,Z2198,Z2198⟩,Z3609⟩,⟨⟨(R u71 Z366 71),(R Z5151 u42 42),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),(R (R Z5669 u42 42) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6926,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3882⟩,⟨⟨(R Z649 u109 109),Z5301,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5848 u48 48) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2888,Z7656,Z2888,Z2888⟩,(R Z4318 u27 27)⟩,⟨⟨Z902,(R Z5417 u127 127),Z902,Z902⟩,⟨Z1962,Z6208,Z1962,Z1962⟩,Z3320,(R (R Z4659 u48 48) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4914 u14 14) u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z945,(R Z5441 u27 27),Z945,Z945⟩,⟨(R u71 Z2007 71),Z6360,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3384⟩,⟨⟨(R Z268 u14 14),Z5064,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1126 u94 94),(R Z5580 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u76 Z2272 76),Z6756,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3691⟩,⟨⟨(R u76 Z469 76),Z5194,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1391 u92 92),(R (R Z5736 u38 38) u48 48),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u116 Z2694 116),Z7220,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4115 u14 14)⟩,⟨⟨(R u71 Z745 71),(R Z5325 u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,Z5968,Z1758,Z1758⟩,⟨(R u121 Z2953 121),Z7808,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4953 u14 14) u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z981 28),(R (R Z5462 u27 27) u38 38),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6448,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3500⟩,⟨⟨(R u7 Z309 7),(R Z5089 u27 27),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1195,(R (R Z5610 u42 42) u48 48),Z1195,Z1195⟩,⟨(R u45 Z2413 45),Z6811,(R u45 Z2413 45),(R u45 Z2413 45)⟩,Z3801⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5224 u38 38),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1484,(R Z5780 u42 42),Z1484,Z1484⟩,⟨(R (R Z2741 u54 54) u61 61),Z7342,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4170⟩,⟨⟨(R u80 Z804 80),(R Z5367 u38 38),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1815 u100 100),Z6052,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3018,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4984 u14 14) u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5480 u27 27) u127 127),Z1025,Z1025⟩,⟨(R u121 Z2119 121),Z6524,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3550⟩,⟨⟨Z334,(R Z5116 u38 38),Z334,Z334⟩,⟨Z1226,(R Z5636 u48 48),Z1226,Z1226⟩,⟨Z2507,Z6864,Z2507,Z2507⟩,Z3854⟩,⟨⟨(R u76 Z581 76),(R Z5268 u42 42),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1585,Z5809,Z1585,Z1585⟩,⟨Z2837,Z7585,Z2837,Z2837⟩,(R Z4255 u27 27)⟩,⟨⟨Z875,(R Z5398 u48 48),Z875,Z875⟩,⟨(R Z1894 u38 38),Z6136,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u116 Z3105 116),(R (R Z4564 u42 42) u48 48)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5020 u14 14) u42 42) u127 127),Z164,Z164⟩,⟨Z1077,(R (R Z5507 u27 27) u127 127),Z1077,Z1077⟩,⟨Z2210,Z6636,Z2210,Z2210⟩,Z3615⟩,⟨⟨(R u71 Z370 71),(R Z5172 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5689 u48 48) u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u116 Z2598 116),Z6965,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3886⟩,⟨⟨(R u80 Z680 80),Z5305,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1694 65),Z5855,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7723,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4330 u27 27) u42 42)⟩,⟨⟨Z906,(R (R Z5421 u27 27) u42 42),Z906,Z906⟩,⟨(R Z1971 u110 110),Z6224,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3325,(R Z4667 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4928 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u87 87),(R (R Z5445 u27 27) u100 100),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u71 Z2016 71),Z6384,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3390⟩,⟨⟨Z290,Z5070,Z290,Z290⟩,⟨(R u7 Z1135 7),Z5584,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2280,Z6761,Z2280,Z2280⟩,Z3735⟩,⟨⟨Z476,(R Z5201 u48 48),Z476,Z476⟩,⟨(R u28 Z1407 28),(R (R Z5757 u42 42) u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u116 Z2701 116),Z7241,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z4123⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5341 u38 38),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1764 u100 100),Z5988,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2957 121),Z7824,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4957 u14 14) u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,(R (R Z5467 u27 27) u42 42),Z997,Z997⟩,⟨Z2070,Z6468,Z2070,Z2070⟩,Z3517⟩,⟨⟨(R u7 Z315 7),(R Z5093 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1203,(R Z5614 u42 42),Z1203,Z1203⟩,⟨Z2434,Z6832,Z2434,Z2434⟩,Z3821⟩,⟨⟨(R Z519 u27 27),(R Z5235 u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1498 u94 94),(R (R Z5784 u42 42) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2812 126),Z7490,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4192⟩,⟨⟨(R u1 Z817 1),(R Z5376 u42 42),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6076,Z1822,Z1822⟩,(R u57 Z3029 57),(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4995 u14 14) u48 48) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z5491 u27 27) u48 48),Z1044,Z1044⟩,⟨(R Z2183 u110 110),Z6580,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3570⟩,⟨⟨(R u7 Z340 7),Z5121,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1231 u87 87),(R Z5642 u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u57 Z2522 57),Z6874,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3861⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5278 u48 48),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5838 u48 48),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2851,Z7608,Z2851,Z2851⟩,Z4280⟩,⟨⟨Z884,(R (R Z5402 u48 48) u127 127),Z884,Z884⟩,⟨(R (R Z1921 u109 109) u117 117),Z6168,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z4584 u42 42)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5037 u14 14) u48 48),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5517 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2224,Z6660,Z2224,Z2224⟩,Z3642⟩,⟨⟨(R u1 Z398 1),(R Z5176 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1290 28),(R (R Z5702 u100 100) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2613,Z6978,Z2613,Z2613⟩,(R Z4058 u14 14)⟩,⟨⟨Z705,(R (R Z5309 u117 117) u127 127),Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z5864 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2914,Z7775,Z2914,Z2914⟩,(R Z4346 u27 27)⟩,⟨⟨Z910,(R Z5426 u27 27),Z910,Z910⟩,⟨(R Z1976 u110 110),Z6248,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3335,Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4703,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z915,(R (R Z5432 u27 27) u38 38),Z915,Z915⟩,⟨(R u7 Z1987 7),Z6272,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3357⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5045 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5538 u38 38) u117 117),Z1105,Z1105⟩,⟨Z2239,Z6692,Z2239,Z2239⟩,Z3651⟩,⟨⟨(R u65 Z428 65),(R Z5186 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),(R (R (R Z5713 u38 38) u42 42) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2638 u52 52),Z7016,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R (R Z4082 u14 14) u42 42)⟩,⟨⟨(R u7 Z723 7),(R (R Z5315 u27 27) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5869 u117 117),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2928 u128 128),Z7783,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4360 u27 27)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4941 u14 14) u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5452 u27 27) u100 100),Z970,Z970⟩,⟨(R u71 Z2023 71),Z6416,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3425⟩,⟨⟨Z295,(R Z5077 u38 38),Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5592 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u45 Z2296 45) 46),Z6795,(R u46 (R u45 Z2296 45) 46),(R u46 (R u45 Z2296 45) 46)⟩,Z3775⟩,⟨⟨(R u76 Z482 76),(R Z5209 u27 27),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R (R Z5769 u42 42) u48 48),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7265,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4140⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5347,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1789,Z6014,Z1789,Z1789⟩,⟨(R u121 Z2962 121),Z7850,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4436⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4963 u14 14) u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1006 116),(R (R (R Z5472 u27 27) u42 42) u127 127),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z2079 u100 100),Z6492,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3527⟩,⟨⟨(R u71 Z322 71),(R (R Z5101 u27 27) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1208,Z5620,Z1208,Z1208⟩,⟨(R Z2452 u127 127),Z6851,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3829⟩,⟨⟨Z538,(R (R Z5248 u42 42) u100 100),Z538,Z538⟩,⟨Z1568,(R Z5796 u48 48),Z1568,Z1568⟩,⟨(R Z2821 u117 117),Z7518,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z5381 u42 42) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,Z6092,Z1831,Z1831⟩,(R u121 Z3048 121),(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5009 u14 14) u38 38),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u87 87),(R (R Z5498 u27 27) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2189,Z6604,Z2189,Z2189⟩,Z3594⟩,⟨⟨(R u71 Z363 71),(R Z5146 u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),(R (R (R Z5656 u38 38) u48 48) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2548 121),Z6911,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3875⟩,⟨⟨Z628,(R Z5292 u48 48),Z628,Z628⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5845 u48 48),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7624,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4308⟩,⟨⟨Z897,(R Z5413 u117 117),Z897,Z897⟩,⟨Z1956,Z6192,Z1956,Z1956⟩,(R (R Z3235 u61 61) u64 64),(R Z4652 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4904 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5437 u27 27),Z940,Z940⟩,⟨(R u7 Z1995 7),Z6292,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5059,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z5577 u117 117),Z1115,Z1115⟩,⟨Z2250,Z6726,Z2250,Z2250⟩,Z3670⟩,⟨⟨Z440,Z5190,Z440,Z440⟩,⟨(R Z1388 u92 92),(R (R Z5733 u38 38) u48 48),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2658,Z7046,Z2658,Z2658⟩,(R Z4103 u14 14)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5320 u27 27) u48 48),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨(R u121 Z2949 121),Z7793,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4367 u27 27) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4948 u14 14) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z975 28),(R (R (R Z5457 u27 27) u38 38) u48 48),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2049,Z6432,Z2049,Z2049⟩,Z3445⟩,⟨⟨(R u7 Z304 7),Z5082,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z5602 u38 38),Z1182,Z1182⟩,⟨(R u45 Z2310 45),Z6803,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3784⟩,⟨⟨Z486,(R Z5216 u27 27),Z486,Z486⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5773 u42 42) u48 48) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7275,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,(R Z4162 u48 48)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5357 u100 100),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1808,Z6036,Z1808,Z1808⟩,(R u126 (R u121 Z2996 121) 126),(R Z4444 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4972 u14 14) u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1015 116),(R (R Z5477 u27 27) u117 117),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6512,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,Z3545⟩,⟨⟨(R u71 Z329 71),Z5112,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,(R Z5633 u48 48),Z1222,Z1222⟩,⟨(R u80 Z2489 80),Z6858,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3837⟩,⟨⟨(R u76 Z576 76),(R (R Z5257 u100 100) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1579 u27 27),(R Z5800 u48 48),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2830,Z7561,Z2830,Z2830⟩,(R Z4250 u127 127)⟩,⟨⟨Z859,(R Z5386 u117 117),Z859,Z859⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,Z3071,(R Z4535 u38 38)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5017 u14 14) u42 42) u117 117),Z160,Z160⟩,⟨(R Z1074 u117 117),(R (R Z5503 u27 27) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2200,Z6620,Z2200,Z2200⟩,Z3610⟩,⟨⟨(R u71 Z367 71),(R (R Z5153 u42 42) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R (R Z5670 u42 42) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6929,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3883⟩,⟨⟨(R Z650 u109 109),(R Z5302 u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1672 1),(R Z5850 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7659,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4319 u27 27)⟩,⟨⟨Z903,(R Z5418 u27 27),Z903,Z903⟩,⟨Z1963,Z6212,Z1963,Z1963⟩,Z3321,(R Z4662 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4919 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z947,(R (R Z5442 u27 27) u127 127),Z947,Z947⟩,⟨(R u71 Z2010 71),Z6368,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3385⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z5066 u48 48),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1127 u94 94),(R Z5581 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2274,Z6757,Z2274,Z2274⟩,Z3694⟩,⟨⟨(R u76 Z470 76),(R Z5196 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1392 u92 92),(R (R (R Z5737 u38 38) u48 48) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u116 Z2696 116),Z7222,(R u116 Z2696 116),(R u116 Z2696 116)⟩,(R Z4116 u14 14)⟩,⟨⟨(R u71 Z746 71),(R (R Z5326 u27 27) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u100 100),Z5976,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2954 121),Z7809,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4954 u14 14) u27 27) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R (R Z5463 u27 27) u38 38) u127 127),Z982,Z982⟩,⟨(R Z2055 u48 48),Z6452,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3501⟩,⟨⟨(R u7 Z310 7),(R (R Z5090 u27 27) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1197,(R Z5611 u42 42),Z1197,Z1197⟩,⟨(R u45 Z2417 45),Z6813,(R u45 Z2417 45),(R u45 Z2417 45)⟩,Z3803⟩,⟨⟨(R Z515 u12 12),Z5230,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1495 u94 94),(R Z5781 u42 42),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7364,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4171⟩,⟨⟨(R u80 Z808 80),(R Z5371 u38 38),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1816 u100 100),Z6056,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z3019 57),Z4462⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4985 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5488 u27 27) u48 48),Z1032,Z1032⟩,⟨(R u121 Z2123 121),Z6532,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3551⟩,⟨⟨(R u7 Z335 7),(R Z5117 u42 42),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1227,(R (R Z5637 u48 48) u127 127),Z1227,Z1227⟩,⟨(R u57 Z2509 57),Z6865,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5270 u42 42) u48 48),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5810 u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2839,Z7587,Z2839,Z2839⟩,Z4264⟩,⟨⟨Z877,(R (R Z5399 u48 48) u117 117),Z877,Z877⟩,⟨Z1898,Z6148,Z1898,Z1898⟩,(R (R Z3120 u92 92) u128 128),(R Z4566 u42 42)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5022 u14 14) u48 48),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1079,(R (R Z5508 u27 27) u127 127),Z1079,Z1079⟩,⟨Z2212,Z6644,Z2212,Z2212⟩,Z3616⟩,⟨⟨Z387,(R Z5173 u48 48),Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z5691 u48 48) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u116 Z2599 116),Z6973,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z3947 u48 48)⟩,⟨⟨Z683,(R Z5306 u127 127),Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z5858 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2905 116),Z7769,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4334 u27 27)⟩,⟨⟨Z907,(R Z5422 u27 27),Z907,Z907⟩,⟨(R Z1972 u110 110),Z6232,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3326,(R Z4668 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4930 u14 14) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5447 u27 27) u48 48) u100 100),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u71 Z2018 71),Z6392,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3413⟩,⟨⟨Z291,Z5071,Z291,Z291⟩,⟨(R u7 Z1137 7),(R Z5585 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2281 76),Z6772,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3738⟩,⟨⟨(R u76 Z478 76),Z5203,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1409 28),(R Z5758 u42 42),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u116 Z2703 116),Z7244,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4124⟩,⟨⟨(R u80 Z787 80),(R Z5342 u42 42),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R u121 Z2958 121),Z7827,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4959 u14 14) u27 27) u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,(R (R Z5468 u27 27) u42 42),Z999,Z999⟩,⟨Z2071,Z6472,Z2071,Z2071⟩,Z3519⟩,⟨⟨(R u7 Z317 7),(R (R Z5095 u27 27) u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1204,(R Z5615 u42 42),Z1204,Z1204⟩,⟨(R (R Z2448 u109 109) u127 127),Z6835,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3823⟩,⟨⟨(R u76 Z522 76),(R Z5237 u42 42),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1553,(R (R (R Z5785 u42 42) u117 117) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2813 126),Z7494,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4197⟩,⟨⟨(R u1 Z823 1),(R Z5377 u42 42),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z6080,Z1823,Z1823⟩,(R u57 Z3030 57),(R (R Z4486 u48 48) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5002 u14 14) u38 38) u42 42),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5492 u27 27) u48 48),Z1046,Z1046⟩,⟨(R Z2185 u110 110),Z6584,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3581⟩,⟨⟨(R u7 Z341 7),(R Z5123 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1232 u87 87),(R Z5648 u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u121 Z2535 121),Z6875,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3862⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5280,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1606,(R Z5840 u48 48),Z1606,Z1606⟩,⟨Z2857,Z7613,Z2857,Z2857⟩,(R Z4286 u48 48)⟩,⟨⟨Z885,Z5403,Z885,Z885⟩,⟨(R (R Z1922 u109 109) u117 117),Z6172,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3231,(R Z4594 u48 48)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z5038 u14 14) u48 48) u117 117),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5527 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2233,Z6664,Z2233,Z2233⟩,Z3644⟩,⟨⟨(R u65 Z415 65),(R (R Z5177 u48 48) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1302 28),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2632,Z6979,Z2632,Z2632⟩,(R (R Z4062 u14 14) u27 27)⟩,⟨⟨(R u7 Z716 7),Z5310,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2916 116),Z7777,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4350 u27 27)⟩,⟨⟨Z911,(R (R Z5427 u27 27) u117 117),Z911,Z911⟩,⟨Z1977,Z6252,Z1977,Z1977⟩,Z3341,Z4688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27715 ok27715)
