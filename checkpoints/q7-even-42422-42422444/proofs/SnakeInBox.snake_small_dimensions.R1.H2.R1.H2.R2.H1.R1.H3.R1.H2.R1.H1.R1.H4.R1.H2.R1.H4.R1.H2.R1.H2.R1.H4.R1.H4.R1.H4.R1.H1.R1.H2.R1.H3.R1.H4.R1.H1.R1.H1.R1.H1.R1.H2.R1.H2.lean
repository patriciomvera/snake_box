import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s22467 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855193843688383250456) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 112162400469046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 130305886822541) (lf 7453205266386399789082) (lf 130305886822541) (lf 130305886822541)) (lf 2040053)) (node (node (lf 42334217805837) (lf 8264898035527627112476) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1008922871206723668) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441649815) (lf 972865486348484640) (lf 119311441649815) (lf 119311441649815)) (lf 3227927)) (node (node (lf 14295474329) (lf 7896017203845363302440) (lf 14295474329) (lf 14295474329)) (node (lf 4228309015) (lf 972874284790382640) (lf 4228309015) (lf 4228309015)) (node (lf 1826911) (lf 8781560002974881234992) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 14832378013) (lf 7896161321232462676012) (lf 14832378013) (lf 14832378013)) (node (lf 1441185969645944864) (lf 792710505600253964) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1974441) (lf 11275395112))) (node (node (node (lf 1597587) (lf 8486313005409049673752) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 123157516910646) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 7305703371390492999706) (lf 7449731143) (lf 7449731143)) (lf 1117028512710705334)) (node (node (lf 647199) (lf 8264952078723155656732) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 9150666041026793046100) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348761) (lf 7453250308979743342630) (lf 53332287348761) (lf 53332287348761)) (lf 3277089)) (node (node (lf 84022336846697872777953286) (lf 7896125290236420390952) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 450585) (lf 7453205256490795139080) (lf 450585) (lf 450585)) (node (lf 53332287299617) (lf 8781623061066245931070) (lf 53332287299617) (lf 53332287299617)) (lf 3391845)) (node (node (lf 6509830173) (lf 9150620983040286703660) (lf 6509830173) (lf 6509830173)) (node (lf 55531042021443) (lf 7010456384819777716246) (lf 55531042021443) (lf 55531042021443)) (lf 1941733) (lf 12080701492))) (node (node (node (lf 13221798021) (lf 112160387203096) (lf 13221798021) (lf 13221798021)) (node (lf 11342766217) (lf 9150593969139103825978) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 8191264180520473935898) (lf 1728595) (lf 1728595)) (lf 17249018097)) (node (node (lf 3288473613) (lf 102265050841116) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 1080989262411497562) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272277) (lf 8781623047872106397734) (lf 15101272277) (lf 15101272277)) (lf 3457325)) (node (node (lf 5972893719) (lf 11275026472) (lf 5972893719) (lf 5972893719)) (node (lf 33539064422427) (lf 7969903241739952013320) (lf 33539064422427) (lf 33539064422427)) (node (lf 15504007363) (lf 8781650087062056714310) (lf 15504007363) (lf 15504007363)) (lf 3449251)) (node (node (lf 12013838499) (lf 954862083089530932) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512300269574) (lf 7453250300183650320406) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129856716849) (lf 123154631229530))) (node (node (node (lf 10268778629) (lf 123155503644696) (lf 10268778629) (lf 10268778629)) (node (lf 12550791339) (lf 1035940071327088716) (lf 12550791339) (lf 12550791339)) (node (lf 12544308438262509879364) (lf 7305766425083811184672) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3260681)) (node (node (lf 5570256915) (lf 8486511165991677591580) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 136354877866086) (lf 12282405043) (lf 12282405043)) (node (lf 6241869909) (lf 8191264189316566958122) (lf 6241869909) (lf 6241869909)) (lf 3178821)) (node (node (lf 85231410240267290920763402) (lf 8486313016404165951532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074909) (lf 8781343810401557757964) (lf 4094074909) (lf 4094074909)) (lf 16040911015) (lf 1116976279800709144)) (node (node (lf 95119098552483) (lf 8486511179185817124916) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613961) (lf 882787995705966614) (lf 1613961) (lf 1613961)) (lf 811091) (lf 7822122132363240767512)))) (node (node (node (node (lf 286739) (lf 7527046284777389129752) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 8412670160794827784246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062970472097464460) (lf 6272631660065350516762) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023543)) (node (node (lf 81000834017453136398098442) (lf 6862963500321660567580) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 1117009263874228308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976533143) (lf 7453232293481722200100) (lf 122609976533143) (lf 122609976533143)) (lf 3162395)) (node (node (lf 12147990661) (lf 8855247895680004816936) (lf 12147990661) (lf 12147990661)) (node (lf 105015642841255) (lf 7453115184498247565320) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913153249393488019486) (lf 8781623053369664536624) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424599)) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 8191210129628363997196) (lf 5033746499) (lf 5033746499)) (lf 16040960171) (lf 1116987274916986924))) (node (node (node (lf 2483101701) (lf 7822239225953552613400) (lf 2483101701) (lf 2483101701)) (node (lf 3288670247) (lf 9150620988537844842550) (lf 3288670247) (lf 3288670247)) (node (lf 16040714443) (lf 7453340374375221149722) (lf 16040714443) (lf 16040714443)) (lf 17249018073)) (node (node (lf 1187975) (lf 6863008536317934354460) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 14362034262) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865689) (lf 7305766428382346068006) (lf 66526426865689) (lf 66526426865689)) (lf 3162407)) (node (node (lf 118209782161559) (lf 954855486019764264) (lf 118209782161559) (lf 118209782161559)) (node (lf 434217) (lf 7969732104954111623176) (lf 434217) (lf 434217)) (node (lf 123709890961569) (lf 972885277557784644) (lf 123709890961569) (lf 123709890961569)) (lf 3424615)) (node (node (lf 123705863938201) (lf 819754094268170292) (lf 123705863938201) (lf 123705863938201)) (node (lf 13758931139) (lf 8781343815899115896854) (lf 13758931139) (lf 13758931139)) (lf 16175177901) (lf 1116994971498381370))) (node (node (node (lf 581639) (lf 8412670144302153367576) (lf 581639) (lf 581639)) (node (lf 11879653513) (lf 126456320278586) (lf 11879653513) (lf 11879653513)) (node (lf 5839151171) (lf 8781623041275036631066) (lf 5839151171) (lf 5839151171)) (lf 3162371)) (node (node (lf 5435957257) (lf 8855355975473992138780) (lf 5435957257) (lf 5435957257)) (node (lf 97318524526761) (lf 15435874394) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564368537) (lf 7453340383171314171946) (lf 14564368537) (lf 14564368537)) (lf 3522869)) (node (node (lf 10805780631) (lf 123156577386536) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 8781623031379431981064) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 8781623067663315697738) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 15235080355) (lf 9150539922645040398388) (lf 15235080355) (lf 15235080355)) (node (lf 14430036163) (lf 7453277321781414592534) (lf 14430036163) (lf 14430036163)) (lf 16175194289) (lf 1138778))) (node (node (node (lf 11342585993) (lf 125354526933016) (lf 11342585993) (lf 11342585993)) (node (lf 26941055131685) (lf 9150593979034708475980) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406084) (lf 8191210140623480274976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195149)) (node (node (lf 1728659) (lf 126454307012636) (lf 1728659) (lf 1728659)) (node (lf 12550856883) (lf 720652914045222924) (lf 12550856883) (lf 12550856883)) (node (lf 6510321741) (lf 855780691592855600) (lf 6510321741) (lf 6510321741)) (lf 3227975)) (node (node (lf 102265051635850) (lf 7822239236948668891180) (lf 102265051635850) (lf 102265051635850)) (node (lf 11732412989545260630046) (lf 7969714092754625363980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9076870067985174806694) (lf 810733704162213916)) (node (node (lf 99517413531813) (lf 125356405981236) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175202411205714526218) (lf 7969885235038023893014) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007251) (lf 9150287705672744402968)))) (node (node (node (node (lf 1138821) (lf 9150359763266782461976) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 8265105215404137693238) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465227) (lf 7453232287984164061210) (lf 5436465227) (lf 5436465227)) (lf 7986798679)) (node (node (lf 112711552966797) (lf 774704903854850076) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 8855446078252865290324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076770979996205891734) (lf 7010555471708161441828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375389)) (node (node (lf 810733705035399300) (lf 7896026211044618059816) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 135802505322647) (lf 7010438362724686807048) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212558) (lf 909831583702794302) (lf 15034212558) (lf 15034212558)) (lf 3277151)) (node (node (lf 6375596059) (lf 9150548925446248644652) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 909804095912099852) (lf 15235326147) (lf 15235326147)) (lf 16040681643) (lf 963869285632622644))) (node (node (node (lf 4630814725) (lf 9150404799263056248856) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 918836584605384762) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412365) (lf 882790194729222170) (lf 53331750412365) (lf 53331750412365)) (lf 761917)) (node (node (lf 1695883) (lf 9150404801462079504412) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043093) (lf 8191210143922015158310) (lf 136903762043093) (lf 136903762043093)) (lf 3309863)) (node (node (lf 7896026202252887867526) (lf 116559507521576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120606745) (lf 7453277314084833198088) (lf 8120606745) (lf 8120606745)) (node (lf 1153045214564941984) (lf 909835981749305414) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3441009)) (node (node (lf 123156108116112) (lf 102266661453876) (lf 123156108116112) (lf 123156108116112)) (node (lf 14295867589) (lf 7453205264187376533526) (lf 14295867589) (lf 14295867589)) (lf 1957999) (lf 1008918476045942860))) (node (node (node (lf 1630343) (lf 116558433779736) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 8412670172889455689804) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916691) (lf 7453250305681208459296) (lf 14295916691) (lf 14295916691)) (lf 3318163)) (node (node (lf 9731940489) (lf 8265096193911231774748) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328744) (lf 125359358771296) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136904298930329) (lf 7305793452179133595690) (lf 136904298930329) (lf 136904298930329)) (lf 3522875)) (node (node (lf 10805780617) (lf 126455112319016) (lf 10805780617) (lf 10805780617)) (node (lf 499771) (lf 7305586270103599759372) (lf 499771) (lf 499771)) (lf 1603345245796859940) (lf 3441021)) (node (node (lf 1351717) (lf 9150548929844295155764) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 7305766419586253045782) (lf 15503909063) (lf 15503909063)) (lf 974965) (lf 15301959780))) (node (node (node (lf 221195) (lf 131951596797976) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 126457528238156) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 7453376406470775062560) (lf 52232775721031) (lf 52232775721031)) (lf 3162383)) (node (node (lf 10537345171) (lf 6715389554328785485864) (lf 10537345171) (lf 10537345171)) (node (lf 1482805) (lf 855771898385514528) (lf 1482805) (lf 1482805)) (node (lf 6241755165) (lf 7453376415266868084784) (lf 6241755165) (lf 6241755165)) (lf 3195211)) (node (node (lf 18143888236557) (lf 7527109346167288709164) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819316910) (lf 7969732107153134878732) (lf 12819316910) (lf 12819316910)) (lf 1974503) (lf 10470121500)) (node (node (lf 99517413499013) (lf 9150666023434607001652) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 999881586957221910) (lf 927853687049044106) (lf 927853687049044106)) (lf 1859795) (lf 6715371531134182948888)))) (node (node (node (node (lf 1204363) (lf 7822230218754297856024) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 12214550582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214727) (lf 765696604417376282) (lf 5302214727) (lf 5302214727)) (lf 16712130743)) (node (node (lf 7527046286980775231620) (lf 6862999529118679597084) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 9150611997831264501844) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348821) (lf 8191147092427720228900) (lf 53332287348821) (lf 53332287348821)) (lf 3522845)) (node (node (lf 954862087519273092) (lf 9150404808059149271080) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1107986125593821334) (lf 8191029983444245594120) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690018385) (lf 972881979022901310) (lf 53332690018385) (lf 53332690018385)) (lf 3440993)) (node (node (lf 1318945) (lf 9150593961442522431532) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 972854491232206860) (lf 14161633475) (lf 14161633475)) (lf 130857723052202) (lf 1035926879670681652))) (node (node (node (lf 1155205) (lf 7822338305145354944536) (lf 1155205) (lf 1155205)) (node (lf 92919941079177) (lf 8486457139288823463994) (lf 92919941079177) (lf 92919941079177)) (node (lf 12396644407632502292496) (lf 8191246166121964421146) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2105565)) (node (node (lf 927837190414745734) (lf 7896044218846057807900) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16040452263) (lf 136353804124246) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509721) (lf 7969903258232626429990) (lf 123709622509721) (lf 123709622509721)) (lf 3244331)) (node (node (lf 18143619768329) (lf 9150548923247225389096) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120508441) (lf 7453367386077380771848) (lf 8120508441) (lf 8120508441)) (node (lf 6913040483) (lf 999907975236288582) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 2886000675) (lf 8265060178308352278580) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 8781370837496880168982) (lf 15369543813) (lf 15369543813)) (lf 16040911055) (lf 1117009265149542484))) (node (node (node (lf 9740061023700435124228) (lf 117657945423896) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 9150548943038434689100) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 792721500716531744) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 11879456905) (lf 116558702215196) (lf 11879456905) (lf 11879456905)) (node (lf 1080961228892078224) (lf 9150621013826612281444) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 104576584825608357357961290) (lf 7969885246033140170794) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375425)) (node (node (lf 1269787) (lf 7527082324569524437036) (lf 1269787) (lf 1269787)) (node (lf 499765) (lf 6272586616372495335436) (lf 499765) (lf 499765)) (lf 13208400242012121219110) (lf 3383707)) (node (node (lf 55528357437477) (lf 1080962874132348980) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564253833) (lf 8191210135125922136086) (lf 14564253833) (lf 14564253833)) (lf 974899) (lf 6198808653873847435288))) (node (node (node (lf 1269899) (lf 6862945485923151052828) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8486466160781729382484) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 909815091028377632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293455)) (node (node (lf 14295474323) (lf 94569274638376) (lf 14295474323) (lf 14295474323)) (node (lf 134152566751396) (lf 909818392448942118) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832804045) (lf 8781541988576371720240) (lf 14832804045) (lf 14832804045)) (lf 3244369)) (node (node (lf 10805813403) (lf 9150422824656682041388) (lf 10805813403) (lf 10805813403)) (node (lf 516129) (lf 7969759128750899150860) (lf 516129) (lf 516129)) (lf 1974501) (lf 963862688562855976)) (node (node (lf 8412526040113757855906) (lf 7822338321638029361206) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 42336231399437) (lf 8781650060673777647638) (lf 42336231399437) (lf 42336231399437)) (lf 991349) (lf 756688306322079768))))) (node (node (node (node (node (lf 286725) (lf 9150341748868272947224) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 7896161326730020814902) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 720660608143589402) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007269)) (node (node (lf 80999653353768227677749252) (lf 9150341751067296202780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1026937269984641108) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804250415255) (lf 999887084515360800) (lf 135804250415255) (lf 135804250415255)) (lf 3277079)) (node (node (lf 12147957893) (lf 810740297943646248) (lf 12147957893) (lf 12147957893)) (node (lf 3691307031) (lf 999895882152001584) (lf 3691307031) (lf 3691307031)) (node (lf 53332690034775) (lf 972874282441506864) (lf 53332690034775) (lf 53332690034775)) (lf 3424597)) (node (node (lf 14832345229) (lf 954857685043019820) (lf 14832345229) (lf 14832345229)) (node (lf 1597507) (lf 7969786150348663422988) (lf 1597507) (lf 1597507)) (lf 2039977) (lf 11274616843))) (node (node (node (lf 1597603) (lf 8855247886883911794712) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 8486529194683838267446) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 7453277323980437848090) (lf 7449862223) (lf 7449862223)) (lf 2039929)) (node (node (lf 647215) (lf 8486313007608072929308) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 7010555472807673069606) (lf 66526426882073) (lf 66526426882073)) (lf 3195173)) (node (node (lf 84023517438318590189256710) (lf 9150503887250951602216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 991287) (lf 7969714090555602108424) (lf 991287) (lf 991287)) (node (lf 12986944728738600452128) (lf 891820483728162884) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424613)) (node (node (lf 6509830169) (lf 9150666019036560490540) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 7453178242589612261398) (lf 55531042086981) (lf 55531042086981)) (lf 1941709) (lf 12214919222))) (node (node (node (lf 73735) (lf 7896161310237346398232) (lf 73735) (lf 73735)) (node (lf 97318121808009) (lf 123157785346106) (lf 97318121808009) (lf 97318121808009)) (node (lf 5839167571) (lf 972862187813601306) (lf 5839167571) (lf 5839167571)) (lf 17249018081)) (node (node (lf 5435957261) (lf 7822338307344378200092) (lf 5435957261) (lf 5435957261)) (node (lf 7583703085) (lf 1117018059967332442) (lf 7583703085) (lf 7583703085)) (node (lf 136904298930389) (lf 7305703380186586021930) (lf 136904298930389) (lf 136904298930389)) (lf 3178801)) (node (node (lf 2214797321) (lf 8412724196293774934056) (lf 2214797321) (lf 2214797321)) (node (lf 34638576050203) (lf 8191264170624869285896) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 972888576092667978) (lf 15504007331) (lf 15504007331)) (lf 3473785)) (node (node (lf 15235063971) (lf 8265096207105371308084) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 7010555464011580047382) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 202317723713616) (lf 126453166162010))) (node (node (node (lf 11342520453) (lf 8486529178191163850776) (lf 11342520453) (lf 11342520453)) (node (lf 12550758563) (lf 1080976068271882316) (lf 12550758563) (lf 12550758563)) (node (lf 12544308438262711230532) (lf 7453340377673756033056) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3293449)) (node (node (lf 1237139) (lf 9150593952646429409308) (lf 1237139) (lf 1237139)) (node (lf 12550840499) (lf 136355548954736) (lf 12550840499) (lf 12550840499)) (node (lf 6241869901) (lf 8781559999676346351658) (lf 6241869901) (lf 6241869901)) (lf 3227973)) (node (node (lf 85232590831888008332066826) (lf 9150395803058917769260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094009373) (lf 7231844329804901122060) (lf 4094009373) (lf 4094009373)) (lf 16577781927) (lf 10201653272)) (node (node (lf 99517145063587) (lf 8855446060660679245876) (lf 99517145063587) (lf 99517145063587)) (node (lf 1777801) (lf 8781532967083465801750) (lf 1777801) (lf 1777801)) (lf 811059) (lf 7895909108658213191704)))) (node (node (node (node (lf 548883) (lf 7822194189957278826520) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 8486457137089800208438) (lf 100616656707747) (lf 100616656707747)) (node (lf 8707854107422429315212) (lf 6493992588950267789338) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147495)) (node (node (lf 112711552868493) (lf 7527046286976412385308) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 14227816532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571270) (lf 7969741127546529169444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195163)) (node (node (lf 14295474309) (lf 9150395800859894513704) (lf 14295474309) (lf 14295474309)) (node (lf 105015642841239) (lf 630578719991365640) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162959) (lf 7969876249829001691198) (lf 123710025162959) (lf 123710025162959)) (lf 3359067)) (node (node (lf 4228128799) (lf 116559775957036) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 7453376395475658784780) (lf 13356277955) (lf 13356277955)) (lf 15906660523) (lf 837768496066019380))) (node (node (node (lf 4630585349) (lf 7896026202248525037592) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 126456051843126) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 7969849208440028119066) (lf 14966972615) (lf 14966972615)) (lf 1153058410315284696)) (node (node (lf 1433745) (lf 7527091322972686172188) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 8855446079352376918102) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 7453340380972290916390) (lf 66526963769369) (lf 66526963769369)) (lf 3211559)) (node (node (lf 118209782145171) (lf 8265096200508301541416) (lf 118209782145171) (lf 118209782145171)) (node (lf 434201) (lf 7453232278088559411208) (lf 434201) (lf 434201)) (node (lf 141302345441441) (lf 1071964470836330564) (lf 141302345441441) (lf 141302345441441)) (lf 3285391)) (node (node (lf 123705863905425) (lf 9150404814656219037748) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295802051) (lf 6493974572352735019030) (lf 14295802051) (lf 14295802051)) (lf 15906676941) (lf 12483387450))) (node (node (node (lf 1122439) (lf 8486457120597125791768) (lf 1122439) (lf 1122439)) (node (lf 792726454291169416) (lf 136351925076026) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839151123) (lf 7453223284083444187168) (lf 5839151123) (lf 5839151123)) (lf 3195139)) (node (node (lf 3288604689) (lf 9150503880653881835548) (lf 3288604689) (lf 3288604689)) (node (lf 97318390276241) (lf 1117024657037197402) (lf 97318390276241) (lf 97318390276241)) (node (lf 136903762026649) (lf 7969849217236121141290) (lf 136903762026649) (lf 136903762026649)) (lf 3211577)) (node (node (lf 10268893321) (lf 9150611973642008690728) (lf 10268893321) (lf 10268893321)) (node (lf 104466155454634) (lf 5903633720499123699724) (lf 104466155454634) (lf 104466155454634)) (node (lf 1603345245797105732) (lf 999917870841004112) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3375485)) (node (node (lf 12013887651) (lf 116560312827956) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 792716003158392854) (lf 15503777987) (lf 15503777987)) (lf 141303419363505) (lf 1117015862219309152))) (node (node (node (lf 11342651529) (lf 9150620972045170425880) (lf 11342651529) (lf 11342651529)) (node (lf 26941055131661) (lf 123158993305676) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 7453367399271520305184) (lf 1761367) (lf 1761367)) (lf 3244301)) (node (node (lf 10403111059) (lf 9150666010240467468316) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 720652914447876108) (lf 12282388643) (lf 12282388643)) (node (lf 6510321693) (lf 7969849220534656024624) (lf 6510321693) (lf 6510321693)) (lf 3260743)) (node (node (lf 837755303000948874) (lf 8412535047308448284716) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015911309487) (lf 8781370831999322030092) (lf 105015911309487) (lf 105015911309487)) (lf 16711999717) (lf 1035913685531148316)) (node (node (lf 95119098552453) (lf 8855473082258443518004) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893214411) (lf 8781541974282720559126) (lf 13893214411) (lf 13893214411)) (lf 2023651) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 94568200896536) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 8486466144289054965814) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 7969741122048971030554) (lf 5436465223) (lf 5436465223)) (lf 7986798647)) (node (node (lf 6346382602072256233604) (lf 8412490002516081475612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 7453277329477995986980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391773)) (node (node (lf 954848893111255172) (lf 8264961092519480180776) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 855784546461073558) (lf 7305586267904576503816) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160269340878) (lf 7969903271426765963326) (lf 123160269340878) (lf 123160269340878)) (lf 3318163)) (node (node (lf 4228112407) (lf 117659287601196) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 7969903243938975268876) (lf 13624729795) (lf 13624729795)) (lf 15235375275) (lf 98965375369268))) (node (node (node (lf 9463472261) (lf 100065759117336) (lf 9463472261) (lf 9463472261)) (node (lf 2751766537) (lf 9150503897146556252218) (lf 2751766537) (lf 2751766537)) (node (lf 62127843434573) (lf 8781532969282489057306) (lf 62127843434573) (lf 62127843434573)) (lf 1711434936395464764)) (node (node (lf 1433735) (lf 100066027552796) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 9150621006130030886998) (lf 12819226795) (lf 12819226795)) (node (lf 119311441764505) (lf 7453367402570055188518) (lf 119311441764505) (lf 119311441764505)) (lf 3326247)) (node (node (lf 963870386017198214) (lf 8265105207707556298792) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 335897) (lf 7969786148149640167432) (lf 335897) (lf 335897)) (node (lf 1153045214564909216) (lf 8191264204709729747014) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3457393)) (node (node (lf 123156108083344) (lf 7822338320538517733428) (lf 123156108083344) (lf 123156108083344)) (node (lf 15369609413) (lf 720658409120333846) (lf 15369609413) (lf 15369609413)) (lf 13503521126143398363182) (lf 1117004867103031372))) (node (node (node (lf 1122313) (lf 8265105198911463276568) (lf 1122313) (lf 1122313)) (node (lf 10994520702001000833034) (lf 8486457149184428113996) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14430134467) (lf 7231916398394055458848) (lf 14430134467) (lf 14430134467)) (lf 3350935)) (node (node (lf 10805715085) (lf 8486457122796149047324) (lf 10805715085) (lf 10805715085)) (node (lf 8855234388183685070992) (lf 9150621011627589025888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711884953) (lf 7453367404769078444074) (lf 16711884953) (lf 16711884953)) (lf 3211583)) (node (node (lf 14563942553) (lf 9150666016837537234984) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 7453160222693544607756) (lf 4094124085) (lf 4094124085)) (lf 9003074083391570215076) (lf 3473789)) (node (node (lf 55528357404707) (lf 117659824472116) (lf 55528357404707) (lf 55528357404707)) (node (lf 127008023044291) (lf 7453340372176197894166) (lf 127008023044291) (lf 127008023044291)) (lf 1007735) (lf 1117019160754192486))) (node (node (node (lf 352267) (lf 136349643374616) (lf 352267) (lf 352267)) (node (lf 11068316686594672508964) (lf 9150666036628746534988) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 52232775720983) (lf 891800692518862880) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 12147957907) (lf 774711500924616744) (lf 12147957907) (lf 12147957907)) (node (lf 3557187621) (lf 792723702625468452) (lf 3557187621) (lf 3557187621)) (node (lf 15101305045) (lf 891809488611885104) (lf 15101305045) (lf 15101305045)) (lf 3391821)) (node (node (lf 51129237069837) (lf 7822257251347178405932) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819284142) (lf 7453232280287582666764) (lf 12819284142) (lf 12819284142)) (lf 16175128745) (lf 774711504212951080)) (node (node (lf 125906229502117) (lf 131953475846196) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 1071939182068891670) (lf 1679437) (lf 1679437)) (lf 1859763) (lf 7527028270378879615000)))) (node (node (node (node (lf 1335435) (lf 7896017195049270280216) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 8412724203990356328502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6375989323) (lf 7969759136447480545306) (lf 6375989323) (lf 6375989323)) (lf 16577781975)) (node (node (lf 139275) (lf 7527082315773431414812) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 125358553464916) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 7453340379872779288612) (lf 66526426882133) (lf 66526426882133)) (lf 3178785)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 7453178234893030866952) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690018337) (lf 999903577189777470) (lf 53332690018337) (lf 53332690018337)) (lf 3490145)) (node (node (lf 2214830105) (lf 123156845821996) (lf 2214830105) (lf 2214830105)) (node (lf 15235375299) (lf 1071933684510752780) (lf 15235375299) (lf 15235375299)) (lf 129757540335786) (lf 1116991671687872519))) (node (node (node (lf 11074117765) (lf 8265060162915189489688) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 116560715481146) (lf 11342766245) (lf 11342766245)) (node (lf 12396716465226540220432) (lf 8781541976481743814682) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2007261)) (node (node (lf 1187857) (lf 837755298638151708) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1026943867054456922) (lf 16040583343) (lf 16040583343)) (node (lf 16711885015) (lf 8191264187117543702566) (lf 16711885015) (lf 16711885015)) (lf 3260715)) (node (node (lf 2214797335) (lf 117659019165736) (lf 2214797335) (lf 2214797335)) (node (lf 11511308763640348606488) (lf 882780299124572168) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 1876195) (lf 1071965570347958342) (lf 1876195) (lf 1876195)) (lf 3375481)) (node (node (lf 6644129827) (lf 9150503893848021368884) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172895966150788) (lf 7453223278585886048278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911023) (lf 14228185172))) (node (node (node (lf 9740061028098481635332) (lf 10201284632) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102815948431523) (lf 117661435084876) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933972369477) (lf 7969786161343779700768) (lf 48933972369477) (lf 48933972369477)) (lf 3178761)) (node (node (lf 11879587985) (lf 1080949679992815644) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 9150666049822886068324) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 8781541985277836836906) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408193)) (node (node (lf 17044376608787) (lf 810742496966901804) (lf 17044376608787) (lf 17044376608787)) (node (lf 499757) (lf 7305604284502109274124) (lf 499757) (lf 499757)) (lf 13208400238163494748198) (lf 756688309610414104)) (node (node (lf 55528894308389) (lf 1116991671688183860) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630345) (lf 8781505945485701529622) (lf 1630345) (lf 1630345)) (lf 1007715) (lf 6346382606463792283672))) (node (node (node (lf 1400971) (lf 7527028272577902870556) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 8855401042256591503444) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151126) (lf 7969903254934091546656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326223)) (node (node (lf 14295670931) (lf 6715425583125804515368) (lf 14295670931) (lf 14295670931)) (node (lf 1499191) (lf 909820591069544490) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 909823887121399856) (lf 14832803997) (lf 14832803997)) (lf 3260753)) (node (node (lf 10537361549) (lf 102266124582956) (lf 10537361549) (lf 10537361549)) (node (lf 4228259873) (lf 7010555458514021908492) (lf 4228259873) (lf 4228259873)) (lf 2040037) (lf 1008898684836642856)) (node (node (lf 8412490009117514285188) (lf 918834385582129206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132727140421) (lf 6493974574551758274586) (lf 51132727140421) (lf 51132727140421)) (lf 958565) (lf 8264898033328603856920))))) (node (node (node (node (node (lf 155659) (lf 92369177608216) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 954863182601158710) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 8191075029336124031002) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007253)) (node (node (lf 81000833945388945089052676) (lf 92369446043676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 1035944469373599828) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631447) (lf 1071944679627030560) (lf 122609976631447) (lf 122609976631447)) (lf 3293463)) (node (node (lf 14295441541) (lf 8264952085320225423400) (lf 14295441541) (lf 14295441541)) (node (lf 7986405399) (lf 1103492972131467326) (lf 7986405399) (lf 7986405399)) (node (lf 53332690034767) (lf 1071953475720052784) (lf 53332690034767) (lf 53332690034767)) (lf 3490133)) (node (node (lf 990879889489084556) (lf 8412670155297269645356) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 7453340366678639755276) (lf 4765294659) (lf 4765294659)) (lf 1117024664420122792) (lf 810742500255236140))) (node (node (node (lf 7158066364012550996100) (lf 9150395792063801491480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 9150611981338590085174) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 792718202181648410) (lf 13893198023) (lf 13893198023)) (lf 1693419988264583256)) (node (node (lf 81605370723245044590002182) (lf 9150395794262824747036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 7453277330577507614758) (lf 66526963769429) (lf 66526963769429)) (lf 3227941)) (node (node (lf 84023517546408279848181766) (lf 112161460944936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120623145) (lf 8191075019440519381000) (lf 8120623145) (lf 8120623145)) (node (lf 12986944727638820388896) (lf 8781541999571487998020) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3457381)) (node (node (lf 87046200935750735069642768) (lf 131952938975276) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042021381) (lf 693636811356061718) (lf 55531042021381) (lf 55531042021381)) (lf 1941677) (lf 12214951990))) (node (node (node (lf 188423) (lf 954846689926742040) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 125356808634426) (lf 11879653541) (lf 11879653541)) (node (lf 6107603027) (lf 1071941381092147226) (lf 6107603027) (lf 6107603027)) (lf 17248952545)) (node (node (lf 2214731785) (lf 8265060165114212745244) (lf 2214731785) (lf 2214731785)) (node (lf 7583703081) (lf 15301640282) (lf 7583703081) (lf 7583703081)) (node (lf 123709622493337) (lf 7453277332776530870314) (lf 123709622493337) (lf 123709622493337)) (lf 3424565)) (node (node (lf 5972959257) (lf 8855446054063609479208) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 8781559980984648679432) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859779) (lf 999910174259544138) (lf 1859779) (lf 1859779)) (lf 3506553)) (node (node (lf 11476983971) (lf 8486457135990288580660) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511622) (lf 7231916392896497319958) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 202317723713584) (lf 136348770959450))) (node (node (node (lf 92919001391241) (lf 8855464059666025971736) (lf 92919001391241) (lf 92919001391241)) (node (lf 6862972516324592599178) (lf 1117004865827717196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564368595) (lf 855771895499833376) (lf 14564368595) (lf 14564368595)) (lf 3326217)) (node (node (lf 1269907) (lf 123155772080156) (lf 1269907) (lf 1269907)) (node (lf 12148170915) (lf 909801899371872264) (lf 12148170915) (lf 12148170915)) (node (lf 6241869853) (lf 972870983906623530) (lf 6241869853) (lf 6241869853)) (lf 3162439)) (node (node (lf 85232590957989897477251082) (lf 98967589650476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 7453205258689818394636) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 10201686040)) (node (node (lf 99517413499043) (lf 9150593965840568942644) (lf 99517413499043) (lf 99517413499043)) (node (lf 118760544960648) (lf 7453376400973216923670) (lf 118760544960648) (lf 118760544960648)) (lf 111830139851395718072385586) (lf 702645110793535512)))) (node (node (node (node (lf 548899) (lf 7895981166252251250712) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 9150539923744552026166) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472097415308) (lf 7453223280784909303834) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8121147479)) (node (node (lf 95118293049477) (lf 7822194192156302082076) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 8412724220483030745172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191327264458147414166) (lf 7453250307880231714852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244315)) (node (node (lf 14295670941) (lf 98967321215016) (lf 14295670941) (lf 14295670941)) (node (lf 100617327796375) (lf 7969624018563054534664) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269340878) (lf 891817185193279550) (lf 123160269340878) (lf 123160269340878)) (lf 3440987)) (node (node (lf 2080595991) (lf 963864884297777196) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 891789697402585100) (lf 13624713411) (lf 13624713411)) (lf 16040878283) (lf 918833289358835764))) (node (node (node (lf 2483134469) (lf 8264961083723387158552) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 131953610063926) (lf 2751782921) (lf 2751782921)) (node (lf 16040714439) (lf 8191210137324945391642) (lf 16040714439) (lf 16040714439)) (lf 1007707)) (node (node (lf 1695889) (lf 7822239228152575868956) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 9150593984532266614870) (lf 12819243183) (lf 12819243183)) (node (lf 123709622509781) (lf 855775194034716710) (lf 123709622509781) (lf 123709622509781)) (lf 3227943)) (node (node (lf 819738705199775878) (lf 8412670153098246389800) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 991285) (lf 7969741112153366380552) (lf 991285) (lf 991285)) (node (lf 1153045214564942040) (lf 8191327254005001420868) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309935)) (node (node (lf 88521156264080) (lf 100067638165556) (lf 88521156264080) (lf 88521156264080)) (node (lf 15369543875) (lf 7010483406417541988374) (lf 15369543875) (lf 15369543875)) (lf 15906676909) (lf 954875280517398604))) (node (node (node (lf 1237127) (lf 8855392002071987912728) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 954875277229064268) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 7453232291282698944544) (lf 14430150867) (lf 14430150867)) (lf 3252619)) (node (node (lf 5436088337) (lf 112160655638556) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 16643981402) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950553) (lf 8191210146121038413866) (lf 16711950553) (lf 16711950553)) (lf 3277113)) (node (node (lf 14563877015) (lf 125355600674856) (lf 14563877015) (lf 14563877015)) (node (lf 104466155454618) (lf 6493929530858903093260) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603345245797105700) (lf 1071975465952673872) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3391869)) (node (node (lf 15235113123) (lf 8265105214304626065460) (lf 15235113123) (lf 15235113123)) (node (lf 14430101703) (lf 7969786155846221561878) (lf 14430101703) (lf 14430101703)) (lf 16175177905) (lf 1117018061242564708))) (node (node (node (lf 6198790635083801870468) (lf 126454038577176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 125358016593996) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721043) (lf 882793493264105504) (lf 52232775721043) (lf 52232775721043)) (lf 3293453)) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 738667312957390860) (lf 12282388627) (lf 12282388627)) (node (lf 6241820749) (lf 8191210149419573297200) (lf 6241820749) (lf 6241820749)) (lf 3293511)) (node (node (lf 102264984453258) (lf 9150404810258172526636) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015844192430) (lf 7010501415318493364236) (lf 105015844192430) (lf 105015844192430)) (lf 1892581) (lf 1116978478823964700)) (node (node (lf 99517145063557) (lf 9150620987438333214772) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758980291) (lf 909809593470238742) (lf 13758980291) (lf 13758980291)) (lf 2023635) (lf 6346436649659320827928)))) (node (node (node (node (lf 1335429) (lf 6862999526919656341528) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 9150548930943806783542) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 7305676349792728727578) (lf 6376005711) (lf 6376005711)) (lf 16712130791)) (node (node (lf 7526974222789667537028) (lf 8486276978811053899804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 123159530176596) (lf 3288719403) (lf 3288719403)) (node (lf 9076798001593970114710) (lf 792723699739787300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440925)) (node (node (lf 954862087250788484) (lf 8412535045109425029160) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1107989974220161190) (lf 7453160220494521352200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967029966) (lf 8191264200311683235902) (lf 14967029966) (lf 14967029966)) (lf 3342687)) (node (node (lf 6375596055) (lf 1026915279752085548) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 8191264172823892541452) (lf 14161600707) (lf 14161600707)) (lf 130857723248842) (lf 1008905281906409524))) (node (node (node (lf 1122437) (lf 9150422813661565763608) (lf 1122437) (lf 1122437)) (node (lf 3288670217) (lf 112162668904506) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 7453376403172240179226) (lf 62128917192781) (lf 62128917192781)) (lf 2105589)) (node (node (lf 1695879) (lf 7527109337371195686940) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (node (lf 15101272279) (lf 7453376409769309945894) (lf 15101272279) (lf 15101272279)) (lf 3162411)) (node (node (lf 963870385950048390) (lf 8412679160297501147176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 991273) (lf 7453340364479616499720) (lf 991273) (lf 991273)) (node (lf 1153045214430691488) (lf 8781560015069509140550) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3482023)) (node (node (lf 2617548835) (lf 7896125296833490157620) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 7969714098252183502870) (lf 13758931077) (lf 13758931077)) (lf 16175194319) (lf 116557561413716))) (node (node (node (lf 79790579942186610048679940) (lf 8486466127796380549144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520700901422022666) (lf 9150539935839179931724) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14430134419) (lf 7305703374689027883040) (lf 14430134419) (lf 14430134419)) (lf 3449251)) (node (node (lf 11879456909) (lf 8855392004271011168284) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 9150666047623862812768) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9150593986187843240088) (lf 7453376411968333201450) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3277119)) (node (node (lf 14563877001) (lf 131952670539816) (lf 14563877001) (lf 14563877001)) (node (lf 4094124077) (lf 675616915288408076) (lf 4094124077) (lf 4094124077)) (lf 1892455) (lf 3506557)) (node (node (lf 55528894275619) (lf 1008905279020679220) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 855766397941694486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974947) (lf 16644104312))) (node (node (node (lf 614411) (lf 6346436651858344083484) (lf 614411) (lf 614411)) (node (lf 11068316684945203691532) (lf 136353133035596) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48934106488855) (lf 7969885240535582031904) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 14295441555) (lf 8264916056523206393896) (lf 14295441555) (lf 14295441555)) (node (lf 11363716799950764785700) (lf 909818392046288934) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101305037) (lf 7969885249331675054128) (lf 15101305037) (lf 15101305037)) (lf 3178833)) (node (node (lf 10478164998020239958042) (lf 8412553061706957799468) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 105015844192430) (lf 7305676342096147333132) (lf 105015844192430) (lf 105015844192430)) (lf 2040039) (lf 810740301231980584)) (node (node (lf 125906229436549) (lf 136351522422836) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 8191327228716233981974) (lf 44535388921925) (lf 44535388921925)) (lf 1728691) (lf 7822176175558769311768)))) (node (node (node (node (lf 1597579) (lf 810731501850624024) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447494) (lf 8486511180285328752694) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7449731147) (lf 8191120065332397817882) (lf 7449731147) (lf 7449731147)) (lf 16577781943)) (node (node (lf 385041) (lf 7822230220953321111580) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 9150621005030519259220) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 855774094523088932) (lf 48934106603545) (lf 48934106603545)) (lf 3211553)) (node (node (lf 47832447000599) (lf 102265856147496) (lf 47832447000599) (lf 47832447000599)) (node (lf 450613) (lf 7969687068957837836296) (lf 450613) (lf 450613)) (node (lf 53332689952801) (lf 1071961172301447230) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 53328528777241) (lf 9150611975841031946284) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 8781623033578455236620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130857051963562) (lf 1116991671687872523))) (node (node (node (lf 1351813) (lf 8855355973274968883224) (lf 1351813) (lf 1351813)) (node (lf 97318121824393) (lf 117660227125306) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396716473473078771728) (lf 909811792493494298) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1941725)) (node (node (lf 1140957193) (lf 8412553052910864777244) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 1117015860944044122) (lf 1450033) (lf 1450033)) (node (lf 14564384921) (lf 8781559997477323096102) (lf 14564384921) (lf 14564384921)) (lf 3309867)) (node (node (lf 48930482233367) (lf 1008898681950912552) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 7453376393276635529224) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 8191327255104513048646) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 11208532131) (lf 112162266251316) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 7453232285785140805654) (lf 1630279) (lf 1630279)) (lf 1080995317645164718) (lf 1117010364661170262))) (node (node (node (lf 9740061028098951421958) (lf 8486511163792654336024) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11611234467) (lf 1008918473160212556) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726248130400632900) (lf 8191147090228696973344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3211529)) (node (node (lf 1204243) (lf 1116978477548650524) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (node (lf 1810525) (lf 909820588586516522) (lf 1810525) (lf 1810525)) (lf 3473729)) (node (node (lf 50029725442067) (lf 8264952087519248678956) (lf 50029725442067) (lf 50029725442067)) (node (lf 499741) (lf 7453178237092054122508) (lf 499741) (lf 499741)) (lf 15504007335) (lf 810731505138958360)) (node (node (lf 55528894341157) (lf 12080332852) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777861) (lf 7305793441184017317910) (lf 1777861) (lf 1777861)) (lf 1007699) (lf 6641530511643681980440))) (node (node (node (lf 1663115) (lf 7822176177757792567324) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 9150548947436481200212) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748119) (lf 8191264183819008819232) (lf 119311441748119) (lf 119311441748119)) (lf 3162391)) (node (node (lf 10537345157) (lf 7527082322370501181480) (lf 10537345157) (lf 10537345157)) (node (lf 3691405335) (lf 96764875636784) (lf 3691405335) (lf 3691405335)) (node (lf 14832738461) (lf 7969903263730184568880) (lf 14832738461) (lf 14832738461)) (lf 3293521)) (node (node (lf 14832345243) (lf 918828888023990316) (lf 14832345243) (lf 14832345243)) (node (lf 499761) (lf 7305703363693911605260) (lf 499761) (lf 499761)) (lf 1876137) (lf 1026913083346157608)) (node (node (lf 8412526037914533249156) (lf 8486421108292781178934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 7010483408616565243930) (lf 44535388872717) (lf 44535388872717)) (lf 958549) (lf 8412471985918548705304))))) (node (node (node (node (node (lf 548875) (lf 6641602569237720039448) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8265096208204882935862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 8781370839695903424538) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007221)) (node (node (lf 81000834017446539126980612) (lf 6641602571436743295004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1080980466318393428) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804653068487) (lf 8781623044573571514400) (lf 135804653068487) (lf 135804653068487)) (lf 3326231)) (node (node (lf 14295670937) (lf 8486313014205142695976) (lf 14295670937) (lf 14295670937)) (node (lf 34638307581975) (lf 7231754255613330292744) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 8191327243009885143088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359063)) (node (node (lf 2214846491) (lf 8486457131592242069548) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 7969849200743446724620) (lf 5033730115) (lf 5033730115)) (lf 16040960227) (lf 837764098019508268))) (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 125356540198966) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 7969786158045244817434) (lf 14966972619) (lf 14966972619)) (lf 16712130777)) (node (node (lf 1187979) (lf 98966515908636) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 1117010363385856086) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 7969786164642314584102) (lf 53332287332377) (lf 53332287332377)) (lf 3309861)) (node (node (lf 100615582834835) (lf 7896161319033439420456) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623129) (lf 7453223270889304653832) (lf 8120623129) (lf 8120623129)) (node (lf 123710025179297) (lf 7969903274725300846660) (lf 123710025179297) (lf 123710025179297)) (lf 3506533)) (node (node (lf 88521223381137) (lf 136350985551916) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953868503918561476612) (lf 8191048005539336503318) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16175177933) (lf 102263910252602))) (node (node (node (lf 319495) (lf 8265096191712208519192) (lf 319495) (lf 319495)) (node (lf 11342749833) (lf 9150620990736868098106) (lf 11342749833) (lf 11342749833)) (node (lf 6107619411) (lf 8191327230915257237530) (lf 6107619411) (lf 6107619411)) (lf 141303889133792)) (node (node (lf 3288473609) (lf 8486421093999130017820) (lf 3288473609) (lf 3288473609)) (node (lf 91882494582086001678942224) (lf 1117019159478976602) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885013) (lf 7969786166841337839658) (lf 16711885013) (lf 16711885013)) (lf 3506485)) (node (node (lf 5972893705) (lf 9150593959243499175976) (lf 5972893705) (lf 5972893705)) (node (lf 94905178124558541550665754) (lf 972852292208951304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859747) (lf 1071967769371213898) (lf 1859747) (lf 1859747)) (lf 3187075)) (node (node (lf 12013854883) (lf 8855392017465150701620) (lf 12013854883) (lf 12013854883)) (node (lf 13893165251) (lf 7305703369191469744150) (lf 13893165251) (lf 13893165251)) (lf 202317723467824) (lf 1106010))) (node (node (node (lf 10268844169) (lf 9150611964845915668504) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 13690945612) (lf 1417261) (lf 1417261)) (node (lf 14832836821) (lf 7969849211738563002400) (lf 14832836821) (lf 14832836821)) (lf 3178765)) (node (node (lf 1466515) (lf 125354795368476) (lf 1466515) (lf 1466515)) (node (lf 12148170899) (lf 909801899774525448) (lf 12148170899) (lf 12148170899)) (node (lf 6510321749) (lf 7453340386469849055280) (lf 6510321749) (lf 6510321749)) (lf 3211591)) (node (node (lf 85772310036618) (lf 6863008545114027376684) (lf 85772310036618) (lf 85772310036618)) (node (lf 4228341815) (lf 720652911562194956) (lf 4228341815) (lf 4228341815)) (lf 131407143297191) (lf 756690508633669660)) (node (node (lf 125906229436579) (lf 123157382692916) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 891795194960723990) (lf 1663051) (lf 1663051)) (lf 2023669) (lf 8264843990133075312664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412490000317058220056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 116560447045686) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 7010510430214329516058) (lf 1695823) (lf 1695823)) (lf 8121147447)) (node (node (lf 112711552835717) (lf 7895981168451274506268) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 8486511196778003169364) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 7969759141945038684196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277083)) (node (node (lf 14295670917) (lf 7822239234749645635624) (lf 14295670917) (lf 14295670917)) (node (lf 135802505322663) (lf 5903633718300100444168) (lf 135802505322663) (lf 135802505322663)) (node (lf 15034212566) (lf 7969885257028256448574) (lf 15034212566) (lf 15034212566)) (lf 3490139)) (node (node (lf 4228112411) (lf 8412679162496524402732) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8781541968785162420236) (lf 14161584323) (lf 14161584323)) (lf 16040878251) (lf 954862086377865268))) (node (node (node (lf 4630618117) (lf 8412535036313332006936) (lf 4630618117) (lf 4630618117)) (node (lf 3288670245) (lf 136351656640566) (lf 3288670245) (lf 3288670245)) (node (lf 16040845519) (lf 7305793443383040573466) (lf 16040845519) (lf 16040845519)) (lf 1007675)) (node (node (lf 1433739) (lf 819740900128636956) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 123159664394326) (lf 16040468655) (lf 16040468655)) (node (lf 14564384981) (lf 7969849215037097885734) (lf 14564384981) (lf 14564384981)) (lf 3260711)) (node (node (lf 963853893275631750) (lf 9150539916047970631720) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120606761) (lf 7453250292487068925960) (lf 8120606761) (lf 8120606761)) (node (lf 1013431976714764448) (lf 8781623064364780814404) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408241)) (node (node (lf 123156108116120) (lf 837768492777685044) (lf 123156108116120) (lf 123156108116120)) (node (lf 117111747289283) (lf 7305631311597431685142) (lf 117111747289283) (lf 117111747289283)) (lf 15906480301) (lf 112159514902604))) (node (node (node (lf 1368199) (lf 9150539907251877609496) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 8265096220299510841420) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916739) (lf 7969741125347505913888) (lf 14295916739) (lf 14295916739)) (lf 3293443)) (node (node (lf 5436219409) (lf 954848888949997596) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 9150612004428334268512) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101272217) (lf 8781505956480817807402) (lf 15101272217) (lf 15101272217)) (lf 3359035)) (node (node (lf 88520954929289) (lf 8855473075661373751336) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816283967642) (lf 7231799293808627335180) (lf 102816283967642) (lf 102816283967642)) (node (lf 13134604253569890156580) (lf 8781650096957661364312) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 8486466143189543338036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 8191147084731138834454) (lf 15503843527) (lf 15503843527)) (lf 1153054011731837104) (lf 15301927012))) (node (node (node (lf 106507) (lf 9150666008041444212760) (lf 106507) (lf 106507)) (node (lf 33538124898317) (lf 9150621000632472748108) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106587159) (lf 8781532972581023940640) (lf 48934106587159) (lf 48934106587159)) (lf 3326221)) (node (node (lf 14161240211) (lf 6641602578033813061672) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 855760903269236748) (lf 12550824099) (lf 12550824099)) (node (lf 6241820701) (lf 7453367408067613327408) (lf 6241820701) (lf 6241820701)) (lf 3342663)) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 12819316918) (lf 7453223273088327909388) (lf 12819316918) (lf 12819316918)) (lf 16712081639) (lf 10470088732)) (node (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893198019) (lf 972859988790345750) (lf 13893198019) (lf 13893198019)) (lf 2023603) (lf 6641584554839210524696)))) (node (node (node (node (lf 1597573) (lf 7527082313574408159256) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 117659958689846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7449747535) (lf 7453250302382673575962) (lf 7449747535) (lf 7449747535)) (lf 16712130775)) (node (node (lf 7527046280383705464964) (lf 9150359765465805717532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 8855464092651374805076) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 7969786163542802956324) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 954862087519223940) (lf 8855256902879259574312) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1107989974220161174) (lf 7969669054559328321544) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 8781560010671462629438) (lf 1843297) (lf 1843297)) (lf 3408225)) (node (node (lf 6375858207) (lf 8412724198492798189612) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 8781559983183671934988) (lf 15235342531) (lf 15235342531)) (lf 130857723248810) (lf 1026919680415924276))) (node (node (node (lf 11074084997) (lf 102264782405656) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 954865381624414266) (lf 97318121824421) (lf 97318121824421)) (node (lf 62127843418129) (lf 7969885237237047148570) (lf 62127843418129) (lf 62127843418129)) (lf 2105581)) (node (node (lf 1695919) (lf 7822257242551085383708) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 9150666042126304673878) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930391) (lf 909818389563260966) (lf 136904298930391) (lf 136904298930391)) (lf 3195179)) (node (node (lf 1253401) (lf 8486466136592473571368) (lf 1253401) (lf 1253401)) (node (lf 991257) (lf 7969849198544423469064) (lf 991257) (lf 991257)) (node (lf 1859683) (lf 972886377069412422) (lf 1859683) (lf 1859683)) (lf 3359091)) (node (node (lf 2885984291) (lf 918833286070501428) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 8191075027137100775446) (lf 14295801989) (lf 14295801989)) (lf 16175194287) (lf 1026937272601968724))) (node (node (node (lf 9739988966106397196292) (lf 9150548914451132366872) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 116561923440716) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 963886882651390098) (lf 7453277327278972731424) (lf 963886882651390098) (lf 963886882651390098)) (lf 3482023)) (node (node (lf 10805715081) (lf 9150539909450900865052) (lf 10805715081) (lf 10805715081)) (node (lf 1080961229026295952) (lf 136354475212896) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232909840411) (lf 891806190077001770) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 972865490711134344) (lf 136350717116456) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124061) (lf 6051225687487578062860) (lf 4094124061) (lf 4094124061)) (lf 61029808136231) (lf 3539325)) (node (node (lf 29140078370853) (lf 1035926877187555380) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630405) (lf 7969849206241004863510) (lf 1630405) (lf 1630405)) (lf 974931) (lf 16644137080))) (node (node (node (lf 1155211) (lf 6715371533333206204444) (lf 1155211) (lf 1155211)) (node (lf 11068316686594672459788) (lf 8265105231896812109908) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232641372183) (lf 8781541979780278698016) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 12147990675) (lf 9150359772062875484200) (lf 12147990675) (lf 12147990675)) (node (lf 12148170917) (lf 1103492970520854566) (lf 12148170917) (lf 12148170917)) (node (lf 15101304989) (lf 8191246178216592326704) (lf 15101304989) (lf 15101304989)) (lf 3211601)) (node (node (lf 10478164998020239958028) (lf 8486340038001930223660) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516145) (lf 7453250294686092181516) (lf 516145) (lf 516145)) (lf 1892521) (lf 954855489308098600)) (node (node (lf 6641602578041397330052) (lf 102266795671606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921869) (lf 8781623039076013375510) (lf 44535388921869) (lf 44535388921869)) (lf 1108019663920054450) (lf 7895963151853741735960)))) (node (node (node (node (lf 1335443) (lf 8264952076524132401176) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 9150593966940080570422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 8781415875692177211418) (lf 6375989319) (lf 6375989319)) (lf 16577650871)) (node (node (lf 385055) (lf 810733700873879580) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 7969849213937586257956) (lf 66526963769431) (lf 66526963769431)) (lf 3244321)) (node (node (lf 47830836371475) (lf 7822338313941447966760) (lf 47830836371475) (lf 47830836371475)) (node (lf 450601) (lf 7010483398720960593928) (lf 450601) (lf 450601)) (node (lf 53332555800657) (lf 8191327250706466537534) (lf 53332555800657) (lf 53332555800657)) (lf 3375461)) (node (node (lf 2214830097) (lf 125355869110316) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 5903651740395191353366) (lf 1613893) (lf 1613893)) (lf 1974509) (lf 1116991672963498036))) (node (node (node (lf 1613957) (lf 9150503878454858579992) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 12482986042) (lf 11879653543) (lf 11879653543)) (node (lf 12396716473473078755344) (lf 7969903251635556663322) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 140753864851676)) (node (node (lf 2214731789) (lf 9150422815860589019164) (lf 2214731789) (lf 2214731789)) (node (lf 3288703017) (lf 15033172058) (lf 3288703017) (lf 3288703017)) (node (lf 136903762043033) (lf 972868784883367974) (lf 136903762043033) (lf 136903762043033)) (lf 3391789)) (node (node (lf 1677910025) (lf 1080956277062582312) (lf 1677910025) (lf 1677910025)) (node (lf 34638710399003) (lf 909801896888844296) (lf 34638710399003) (lf 34638710399003)) (node (lf 1892579) (lf 8781623065464292442182) (lf 1892579) (lf 1892579)) (lf 3424633)) (node (node (lf 11476967587) (lf 7896161325630509187124) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 7969741119849947774998) (lf 56630687948871) (lf 56630687948871)) (lf 1974385) (lf 14362402902))) (node (node (node (lf 92919001325701) (lf 9150593950447406153752) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550774955) (lf 1026932871938129996) (lf 12550774955) (lf 12550774955)) (node (lf 12544308438262711230546) (lf 8781442900588476366880) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3227913)) (node (node (lf 1812127763) (lf 10469720092) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 9150666050922397696102) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 7969903260431649685546) (lf 6510321755) (lf 6510321755)) (lf 3547567)) (node (node (lf 50031738724379) (lf 8412526040109193527340) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 693631313797922828) (lf 4094074925) (lf 4094074925)) (lf 16040911047) (lf 1026904287253135384)) (node (node (lf 88253503491431971867082756) (lf 8412724202890844700724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564237449) (lf 7453367393773962166294) (lf 14564237449) (lf 14564237449)) (lf 1007667) (lf 6715317487938654404632))) (node (node (node (lf 1155085) (lf 756690505345335324) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 117661971955796) (lf 130303739125925) (lf 130303739125925)) (node (lf 122610110881943) (lf 8781559994178788212768) (lf 122610110881943) (lf 122610110881943)) (lf 3211543)) (node (node (lf 12147990681) (lf 7822230227550390878248) (lf 12147990681) (lf 12147990681)) (node (lf 4228309031) (lf 96765278289968) (lf 4228309031) (lf 4228309031)) (node (lf 1008927826794610844) (lf 8191264192615101841456) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3342673)) (node (node (lf 10805813389) (lf 9150503889449974857772) (lf 10805813389) (lf 10805813389)) (node (lf 401441) (lf 7453277316283856453644) (lf 401441) (lf 401441)) (lf 2040049) (lf 11274616839)) (node (node (lf 8412526040113556504708) (lf 9150503894947532996662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249052440094493458444) (lf 7305631313796454940698) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 958517) (lf 8486258962213521129496))))))
set_option maxRecDepth 524288 in
private def p22467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c41a182a303721ab214cc2991c891b062a280248d6f107c70746b18e6a1b0214cc2991c3e10cc7288db9026e1adc0238e571636031c1158dad1c221ac272bc1b900e60a641a186ad84ae1ae439c86ac9cab031c326c0430c9a1ae2729c37b16411ab63568dad808e0bfc7218dac9ca310cc727c1491b7301346dc4e4b81a606b270fc43306ee308c70f8ca49c9301340a7812c9c3f331415181b91c8201340a78d83025a05bc06e86c28d7b01cc1a182570d7a1c4c33686c30002020a6e4c2510d7a1c4c3368dc9010537f60b78d828da709ac1348b6e8d8701cc0c783431bfa058235bc37b18991a7628e8cba8d1701cc350869d0e561d2435d868b1c3d10ce2198cab19ce30a46648bd30cf21aa61bf8c628cf306e40388297008e19e45c2826b04a21ae439c86ad0606392233cc1b9052e011c18182291b5a1ab439c86b91c620942219c377184632946628bc900e2063c1a182a303720c1c12b83698d6e1d243698368858f030402381b5044609c401682050d621aa438987470cf219b436180a5010e0b1c2198cdc9b57392c5d18307053236ac726c37b180136ae0dc8073008e03441148dad0d5a1ce435c825104ce36aa725c1b900e60a641a182570d721ce43568047053238fc724c2291b59380e0c78047060e380a02ec0c700b937a6039807704ae094c0db82671bd232221eac05107a937f612b868f9bfa1a3a723c3771949390e1148e429b6b06341818db49c8b0ddc6624e43845a2cc2720c37706f2315a71fc2ff06022ef26cac0371b2901b601a806c8d131d1c3444e3d80420eea71dc04f0572158410e4e39837a07ea71bc3d1092138d606c823d05560b5a6d7cdaf04ad388671081b29c6719dc0524e3184ce37b2346c0470d1938be26785349bc7378c0434e2d896a06ca036c14b00d938ae1578e089c53170421d4e278a4e12420b6c07902d9389614e8dac8de31d243784e2381b602e26eac0a51baa048a710c5170879387e12b800902c1387617d83749c37009c0434e198cbe1ae2338c0a50ce21d1c37a843a8cf719ec0524e1785f60da26b8c51d1ae1385633880a49c27010c02e4e1180ba1c4c3314e0f814a19c43a3865b00b1383602182270052015202bc04300ad36d60218dd70e261ac41028009000636d26ebc0430cc61a146eb46d58e561b52346c0df031a01cc1a1830702c2380c340868c9c171c4c35e447f809a11fc09746e38e721b8a377c6d70ddd38262e482d69bc7378c0524e0788261c02339c673014935c6052843d1ae219c2702c65f0cd5380e06f81209c03137c223850309b5369e0278da69bff1a0434f4dfd8e561aea6fdc6ff0dae19ba6fcc6bd0e2619b26fbc0d505020b3a6fac07701aa0a046f44df38556085a6f8c6330e7a1d3c3a64da78556369a6f7c6810d711cfe3a0873e8e0319e405246cf8e9e1c0232cc6590d9d05b6072816c9bdb034c6d54deb81ae053c0364de1885e14426dfc0d11bc136be0528dbf0d6d1ad63a386b49acb1ce435647598d3e197e39c865e8e6f1d6436746698e9219a22f2c5e50c66359439b471f8bca36bc38f4de98076024a6edc073008e06e46ed82510d56379e3a486b69bcb061c0b880a5010a378e33887470ccd378603b80330125194e37780a50ca619ea33ac6750149377e05283c30cea1ba639c86e89bbb1ac438986ec9bb706e41034dd981be374a6ebc055000204826e9cdd301491a0639c86809bab1a0439c86749ba719dc6c581209b5701dc0bf8daa8cfb1d1c33e4dd183b625926e7c72b0d1d373620780b89b970bec1b74db19b621aa26e4c16f0359371e0c681209b8b05fc0d64dc38e8e1aa26e0c04b00d91b963a386e49b7f1d243394dbd855a0dc26ddc2b706e105a603c81689b73038c096464d8c9a197c02e4db78d061cac3574db5824201546d9c67d1b631d1c32d4daf8eb21cda328c6510d61080615b831883f307e400a82009b5b06e41024dab8072024a6d4c04f056e369e0de82169b4b013c15b81bd04311cce2e286578cae1cca6d1c07902d9368615d83708c5718141d884f908d1072630284b10c55071e0e381c90bed367e09483188e33057c0ba46558e32195439f862492bf0ca44af474b8e9618ca381c7030caa1d463a886329b3b0b142e246d98382009232cc6590db1366e01d81fa9b3318043154d978d2a1c2e3a087028e0f1d6438546e18eb21c1a362c7410d8919261d3800f0dc21d1c3244d9580960364121806c9b270bdc073811089270e4c2494d91815a14426c7c42b091214326c6c6eb1b171cac3414d8985c60be205ac0b1016a00926c3c5fb0aa2361631987230e821d420e0c1c1038617da6c1c0d7029e06b26c0c42f017135fe07484569afb13d42044d7b80420e3c1c8811705ee17da6bcc1491aef038c0894d7589ea10326b9c0db05a935c63a386f49adf03cc0f280249adb0abc2de449380fa10941f8448d892617b42464d6b83ea079c0124d6989fa18fa6b3c4d90c661c2c6b2c7590e95358e0e282649ac31cf4390c74f0e41357e31684e304e709cc6aec6330d821cd43a94d5b8bd216bc6acc4f50c7d2aae2fa85ed041e0c62548c0ef02cd29ee53d8a9109362aaa53dc49f094a29ea6abc44f08a200926aac2c30b8d0d1631782df06ce0d441a24d53838a0ac410f491786460cd448b4d51858609ca312c5f90c49) (q (ReplayFast.packedGroup 6 0x2e42395c38507850efe3a78bec871702940dc829505320e2c5b28b2104d6094435c8d65040a0bec6e5874f1b722ec21c5c1b9008e0a540398ddd161209ac39582510aaa1ae470586811aca081417d8e4f162a063406f81230e0211ac1df840f167a0f541c1838b001e00bc59c4ddd9af6091c0a88d7b03720a5414486d304a21ae46b282050b060c8c4084dd78e9e2d4a14cc0a500ba00e46eb8b2101a2372c7008ddd012e0a646f1c24718950a660dc829504d2094435c85a31aca166c10285f305f60a626eece01048e16941454dcb8296372a6ebc0d302fe06b40a881490e9e2c526e5c74f176136b66e186b5040a36b412b4db78b4618fa6d6c33d1b9536260c88d6f883e1c023a7c3031c3e36dc6e3436d85760db23a6c2fb067a0db2237c7070a0a13621b4c1b7005205ce1288e1900a902960528172868316941464311805a06dc0418df904a105ce1bf8c4c814b017405281731bae0c161108d7a85fb2ef418e8dc68377091c6e0417396e603041358af915ea0a543a68b2b004e0c4409b814902a601545de8cb90cb619740c680df1ade19f435a866905fa0c14091825304a2020c2378341037605cc2f24311804e0da464480c104d62bdc6d680a7015202ac6ee8bbd01c6393c09783110e9e038c01e8d89035e35e422684f3095a07042fb8469072200926eec027027e35bc6edc2fb06e536b601381ad0e9f05bc041874f0cd51d361b48c89048e35ea336ce1900b10da6060826b052a00b40db82510d72382c32f86810d4a19b40ef808302de0cac18e8dc700aa2ef46c18b2a814b017414a807300ee034c3a68dad044208d45958e0106d202926ebc235165536b63a682fb1b5910061c8838f0bed0a1e01d82870802025a052c13705f6053c5de8045031a02946e34db38322105433a4dad852a37b433b86a904ce2cac09b8149018e2ef40c68dd71b8e382c6c582510cc2000c02a4d6f80aa36cc6e3474d8cee2cac11a86771656031c02e817f0d521d346b74dab8b82105c21d4ce785760dca3a6c65b0d6a034c14a8e1086d3033c65b4299869e0dba02ec29905f61d3402e8ce71846331414f8343031e06e41b482569af7035c0a88757806a370202ec05d0ead35460b7814901c635423abce4519910c6e0608297005a06d413882050d5619a46fe808280bb1d3414b805d05320bec0dc831b16ba09ac3ab8250863706e414b831b0eaf1ae46b2822904091ab66b28e1e8637095c128834304d62e1202ec74d0636017467386ad184504e609c8dc680bb01743ab46a982fe392a02ec74d06360a6417d86a91af62cd4631822b1c3e1944331814300b935ee6bd822b1ca535ee0dc829705f6387c3558de704ae0d0c7264d6f826e384a6a8cd89025e187c18a46a985f6390c0dc82970cf3387c3558de71c62094218dc31b0cf23904673467986361d3414c82fb0cf231441bd8cc88cf319e47268c288cf308a40dc82971c3e1aac6f3825706861aa218dc0330e9a0a6417d867919ce308c662829f068606e412b86b91aca08141108d9306270c4c2f7831a8cf319e43abc37719911d560678cdc8d6737741e146798e9a00cc14c82fb0cf2364c0a78377006603440dc82970442387c3558de704a2099c04b83f30d661bfc6d682c30366145c21f8d108cf31d346d58bd30cf230a23a7c65f00b11d367238caa80bb010c02e46bd853e1af23a4c06f1bc51d1e05f8de48e8300fc6bd4739820635ba361c29f0d851cd606d81b08e5b01bc70d472b853a376a02cc04300b10156021805480b7010c02d44d98c5a13622a7c5fb0a9d05860388160840b011c102408780de021a12ac07304a90946039825082c701c40b143c380920f0a041c06f01050fa603a83e8878301241e043c580920f120b2c07102c9081e02382068413011c1044123808a048a092c045024904860228120810b01bc042408980de022217ac5ff05e9118e2fe846288c317f4230445f8bfa117a12bc07304ad136e31684da868f18bc1a3445d8bfa1172129c07304a51ca61ad8d508aa317ec2a8454b8bf6152a2a6c5fb0a9901b6026806c8e4b1d0439447098e821c22391c7410e451c763a7874c8de71d3c37946bf8e9e1afa349c74f0d251a9639c86a48dbf1d1c70a46d18dbe1b42364c6df0d911a6636f86988e371c7438d470f8e3a1c3a382c71d0e091a5e38e86968e2b1cd439246d78dae1c5237fc6d70dfd1c4e389872c8d4f1c4c35347118e561c42366c72b0d991a8639586a08c971d2432546a38e921a8a319c7570c651d4e3aa86328e9b1d34319464f8ea618ca007c64f001d192e325800e9c3f011c7124dc781be01146e34e0181a200cc6e04df3809e37ca6f5c62d1c01364e0258dea8393185c0e44d89807a364a1f8c07d07e1026603b8098812f01dc04b4217809e085a10fc04f043d086e027821a8433013c10c421d809e0872132c07b04c9358e03d8d62825b01340964133809a04ca09ac04d0269025603b8094812701dc0494131809a04c2097c04d025d154e301855288d3181423442f98c0e0be2548c0791521059e03c816682d701e40b54d538c0e3622341c04f1aa519de0bf81511c950296341872b0cee0292708cde9067a0dba052c0a51c1f012c20780b9057610ce65e8417196d0a6621982991c9e1aa46734dad819e344214cce1f0532308c65286ad998a) (ReplayFast.packedGroup 6 0x1ade6088ca100ba31341048b73001a1ab417e8c89006e090c05f817106f232ac0c380d900e2052c0aa8bbd197201140fb8e0f0dbe32dc34d8d0083ef006c3b380ff03ee07f41418dc885fb02fc0b881b7005a09b4041866b0d021a940a582fd03bd1ab606c867784921d5a104c00d1822328402e8c4d06f232ac33b82090a0f033465b4209814a322403b818701b2012c2838209054232f40a581550cdb2ef465c80df0cda1ada052c2ad014908262838077055a036402581b702962ef46e682088a0f01dc156818701b2012c038816f1b7e37d41338c89029605540db8bbd19721ab405182a1197a141c35bcd811975141e06f818708e6146c091867f0d0e379c36b825502be141a356c0450d5309446f38dcd0ce519de1248e008233044c08c80e705f10db62de833d8a7e166a18dc4af089a18aa104c18700e2011406f8e330d1e362c19e8e1d1b8d05ce1c283c082b716d405c40a5848637da050c33d06e10176006800f849235ea006c05d001a32946118cc5008e0a74038815b026e003c5988e430286051c09f8c5719fa2f243548e4f01c62dfc17d847f025e02f470f8cff090219440c88d6f19e1003e09b8ca5001e08841128c93006e0f8c6e08cfd01ae051462b400f801e02841048c568143372c0b9400f998a19dc5bf831b194a00d409b80d71b821ab45e480a5194a01c400781b9053a011c3808e0b0141029667d80a506da006409746ad80e20a74023818d02820c0c67e8e1f07b2194467d8e0719e119de6e5831b98ae05141f18cfc82b700346118cc5194a056c5988e430e9e2f2418d8c57018a061c038829d008e384c32d8dc30dbe387c17d8cfb014a122607181348637331418d80c919f50c6e3a78c7d17910b1e32d8dc31bae387a0adc00d194a33140dc829d008e308c0ad8c5719f603340c3807107b60f8c6788cfd0826148433986df1bce1a6c12881a504ce05bc0b88dbf16fd08260668cfa82b70c140ad417396fe030c67d415b801a33146528c230e9e2f2433b8b7f006a05ca007c247194a06e4038829d008e324c016826d06220f6c1f0825102b633c46778e0b070a003a0b9c1b9053a364c72782fb1c3e1aac6f380a184a209b405040a588261054678848919fd02861238c92801b0294023829702e6305c0388229001a04dc0508b2f018e050c0a3813f18a2337c5e086a901c62ddc097847f004e12046708cd503221ada050c20918a2051405042098cee2ddc11482091782375c18d8c8d006e36aa104c14101430f8c66f400d82e600341bf8c50801b05cc3aa80a502e608a460b8297058e2cbc6da8bc10d5a2ddc10480a1032233840a48229165e009c02a865b1b861b9414b8db51782375c102800d01c604bc235848907823352104c229165e0a5c6da8bc10292011c14b807104522cbc01380550cb61b7c2078dc31b6a2f046eb82090aaa378c097802107aa37726f1cde319c2105466e4de38912377666a841319b9375e17d8e4e8d5b05cc0528c17058e1ab45974d81857636026e4c53b0b351ab614b82291b6a2f040a486a8858f02940b98229182e19dc5bb8035058e06345e086ad1b250b1e0a880d71b8205cc33b8b77014a08a460b82c70d5b393c17d831b0d590b1e0388297058e2f026d9c59f0b350b1e18182c70d5b091c6464173814a06e414b86ad04d6094435c8d6502e608a470f837f05f60c0c6008e4f17451ab61bf80a502e608a45ae81b9052e30046f686a904ce05241288ba30d720c0c3564dab848e364a3acc5211c261d640d24d898606371a188c26d0621029660880a51941340629081a486db0db4209805119e11b4e0e081fa8cdb146c23981a51bfe048a1b6c40f082e02e415d8d0085330aec2de417386fe029411481728377099c04b4173814a06e414a81bb018e0a640b98b6504d6009c12886b90cbe0e2c02a4173853206ec06380a5052a01740b980ab0cda04dc1b6865b00aa009c0a48dd68cdb031c0dc82950da6378c6c4826b004e19b41284d89808e01cc0a3813f17262d4c72780e305f611fc70f8b95171735946d946d3818e06e414a8e130cb6370c35a820504a20bec1358e4f1bad0db60dc836c82e70a640dd80c7014a06e414a86d3026e05246eb826b004e05ca369c0c70372011c14a80730da636ac0a3813f17262d4c72780e305f604bc23f8e1f09022e543288d89171536ae0dc86d3018e375c63ecdab1c9d1b4e063829500e609ac0138dc8853306ec06380a5052a377414c838b80e604dc0238147027e31ec5d880e3025a04bc23f82fb090231f470f8c71032219446b742999bba06ec06380a503720a5402e82990156384c32d836d9b861ad4102874d04ad0a660638dab0532312c01d838b04ce025c1f981b918f2031c14a8e130cb6199435a86ff04ae1b4c19e836d18fd36ae17d8dab1c3d1a3e0b0868f04ad37760dd80a501a6377409b8dc49bbb031c0dc82951bda099c32682509b5719443318e128da7031c6d5438b83720a5472a82508533031c14a826906d106ee05281b9052a0a646ee81bb07162d920ddc1b9052a06ec1c58b08837704dc06b86d3006e06ea6f1c1b9052a2e441c5c26b07151b4e0dc82950da60e2a6eec299014a377459081371c02378c0dc829504d20e2a6f2c6ad0d71377614c8dcb826e1aa21c5c2510d723594190820485330e2c06780c10532))) (q (ReplayFast.packedGroup 6 0xb1c02a4255831e094c14e82551bd90c1e006802b000209bc14e81b900e6011c183864d04ae0d0c5c2802700aa196c32e86611b861b7c33486a11c3e0bec7278c6302e202140d284311a210c1e006802b00020a740398047060e2c1412a80390126025c0c18e130cb61b7c1b486a91a2d0da615782d50b4e172c31f43118b46166a183c29d03720d0c326825684df0a740dc830717a60d0c36b825702de1ae432f8e0d00aa2eec013826e860f0a746da426f9bea2d4a12ac26705020da464d4001801a1ab40004165844a2eea06ec187031a2ec2050c2490eb50006015829d037201cc023800d0142036406a80db16362cd45908b0904a62cfc1a181710d161a3c12b8255034a00046f386670ce610c404240a1805600340508c2916360374070c3791801037614e80dd02de05fc5ae816506222e8c606814f1b29037614e81b901c22d740b28ba3029e3654606826d01b9059614e81b9060e35ec11082431c3e3034355826d1bce0942070c29d037237d46df8c0d04ce0376112825105fe3792050c02b053a06e40398047001a028406e82530a0a1a345728ae7166a2c841a186c30d7a09543458257000203841378667034a1aec6f3808509d2373c339874b08de0592346c29d06221a3464d82431b2a01b4631825302aa344c09c867d0d3606942908d108d1b0a74188868d0ece052c6ca83791895141614e81b902de05c45908c63006a0d0c12b86b90d021a947018bb101c6052c0368d950222088462582f1005a09b40ef40dd853a06e43a680dd166a0d0c0c7868d04ae2c5435d8e4f0daa385a06ec29d0622037464d8305848635ea06ec29d03720d0c361825701ba1ae46b285051c920bec1828e1e8e9b0a740dc816f0e9a2cd41a182570d721a047018b15029206b23a6c74d1af608843a78d8317a51d3614e81b90686095c35c8d651b0614166bd8221050f38fc70f40a180560a740dc8073008e0034050828704a61d3459a8b0916420d0c34680770d16095c58a81a50d76379c02685171b9e19cc0b2840f0a0a2d0c6c780b9167a0abc2108b448e9b1d345c2837916c91d36015800d0e9a2bd6124806c8e9b2bd45e981390e9e1a0411082250e9a326c68b82af1bed2bd614e81b90d3b0d0c34682570d72359434e876786f22ec2143c0a100560a1c59a8b090d1a2c5421fc1491b890a1e050802b053a06e41438b8506861b0c346825701ba2d4c35c8e4900da359417d843e850f05fc143474d853a01cc023818d0cea1aa620b8d10887f088470f40a18056028421f86a90d6f2cd41bc8b208d530a740dc86a9170a0d0c12b86b90d0235947018b530d3b1a7403646a98096094c0b7829d037201cc02380771b7e099c35446b583720a7412886b91aca1a7611084d985fe387a21fc0a102de00ac14e81b900e6011c1438b3516120d0c0c7807704ae1ae46f386810ce6380c2078b150867013405c428780560a740dc800d050e2e141a182570d721a047018d8316a50a1e14e81b91bea36fc13382510d721a046b28d830272380c71f8bbb044a387a09ccd8917a50286015800d055e0284584813904110286157829d0372011c14380a117210a1e157816f027236fa129c18f030e318a104c16f03ef00e40494139850a1662050c073170a2e5c1a1818f082e36ba015c00d182232840fb8b2b00562dcc0508139041231341298187017a009c57c8af500ae196c32e86610d1219a43508083010a0694137824f09d205840b2874b01c21c1c65b851d09b1094e0068c1103ee2cac0158b73014208246268187027202f4013804300e232dc02b865b0cba198436f86690d42021421881a4841300346088ca103ee2cac0158b73014204e415680bd004e036c104809f0146015c32d865d0cca1a2433486ff0106099c12782d502c216fc06f8cb7177a05247104209801a32840fb802b16e602846088b2b01b604e415680bd004e0c4464480570cba19a40418267048a0b3a09cc2ad017a009c0b78171189a036c0d68149177a015c32d867d1bb6371a050c1f7165600ac5b980bd004e32846088cab0142095432d80568143304465081f7165600ac5b980bd004e003402b8171189a036c0b78cab031e0d0c14f80bd008601c432d86650d6a1b7c37f825304ce020405082d50b7e32dc21f8517036102861578432805707dc595800d0056088405082ad046637dc64440a1841205fc0fb8b2b005600346fa8233191100ae00680d500ee07dc5958043182201c46508af70d6e31340c380c501421b5c65582ad027200a40158c89196637d41408287030618fc65b82d50b96384c65e865b0542105c36f4139818a061c021807100aa196c330865f0cfa1a2435081a50d3a2ef406f81390e9a058234ec04d0172103c33a82a1197a360434e8cb68eab13e431f46d784aa196c02a800100061b0a12ac343053e1a2435a87550012095a050c0c501aa05bc6fa8c89007206dc014809300aa099c32d83690d6a0a4c14f8255014232aa35bc00d03ee328460886b702fe1b5a3aac343031e058236bcb2b1bea322401480d5053e0d0c6f486b90cbe016a0fbc00d03ee0c1462683790d6f32ac356c2ad0cdb0dc41b982fd85d20d3a104cc4d06f232aa0fbc00d01b2012c6508c1100ba31340c38379195608245b98171017e1ab417e8c89048600dc35b82a1197a052c0aa81f70cd9) (q (ReplayFast.packedGroup 6 0x2f620aac6690dcd052606480bd018e2e0209cc53f0b29030606083f9005e021a06ec0c107f200bc3a440a596ca0ff463540338066025202ece3f17a5011e075816a805b16bc205402b899e003e29986390a5d0036072817902d50026061802f07fa021a000c00d00020024650800f165e00ac0a18c508057003c5978137045a051c09f8cdf1782038c097847f08d612046708cd5083e00ac5bb8027017a016432d86e507820e141ee8cd28057036c6e2400f81b2003c628813b15ea2f02004c001027202ec00480c5019202f463c81371b8a2e42004c13900ba055402e81390056000409b800d005a00240238b208013029401c80e301760a740dc8d9500da0884004812d01ba04ba004c149019a0024631414980123442023c0cd167d00b609c8001005a033409d8bec805b04e401581b9008e01cc0008137001a05240168b21014a2ec46ca8e0101be312c110830307b20f7c70f8c7118d61aac1c280310c9500b60158001001a1ab40164149827200040a48bb1028231ea0a4c0bb026e06b40bf81490282350c0618b9282932fb40618b52805b003c0164139800204e40a48165028630020b2c149027200ac0b28000833f151c3604165853a08b40a1838a82c7058c20a841f1a61058e6a284131a65052609c802b000200340a48c3d02c61ab4614416381b60a740238073026e06cc116814705fe387c61f86510a4e310420a81970e0105260068001005604e435680db053a011c03981370366058c688822d028e04fc6898bd30a4e05247274163845a00220a4c2fb1a2a2e2c70f41398056000402e813916360524590416189f618fa0a4c187053a011c0398137167e051409d8b41162a038c23f812d16860bec20a87010ca20ccc70f4139801a036400081370ced002614e8008810b0ab416a405d801a00ac000805d16361ab4016c29d06660212015c00100562cac0168143189902861cb83950bed00b6000813700562cac0a38cb9027e2ef400680e3025e036c716402b805601742838c4c8057003400081371b2a32240db8c11006a00ac6268187028a04ec65c8bbd07b2038c65a8cb70092104c0168cab025a04bc18584af05f20452016c073053e0d0c6d7402b801a000409b80d9006a37041108d95191206dc0158b73005a09b40d6816f010619ac352832b03bd00ae06c80351b2a37b40bf828501410006000802b02722cbc0648cdc827300ac000813918a2033466e4139800200ac09c8b770186337209cc001017600340198ded02fe054414282810143025408c83b109f2100a015c0010142032461e8001014202f4062809d0056003409c8b6502921ab45c2414983720d0c12b86b90d0235947018b531c9e0bec1168e1e8273000405080c9018a02ec015822d18f210fc1df40a18002028458d8139017605240aacc01019a30f20a4c17f02a206b209ccb5d018630f2050c00d0d5a0282070c11509f6061206ec2fb0616387c17c86ab022a379c22684af04a218ac0dd40a5814a02fc0668b90814b2d940618c7881430294050802b00021adc06e8c63019a344206ec1b9013a02ec34e40a5801a00ac000809d001e2cd405280850686038c0a48e4f025e187c18a82e105d20ca440a40a18056000405d800d0e9a1414050819f16c90286006802b000202740b78df501422c9c1128084814306e404e80bb0412099c12886b90d02028457a8138814306e412886b91aca1d34282816f01421ad403640a181420a1a004c1b9001102860dc80a5014206e46fa8dbf04ce094435c86810272380c0b240a1970a02845a940a583722cd458a80a18686380c6f78256810b06e459a800986860bfc6f282568003003435680a10002305c57d802b001a0af466482a3031e08b417f8db5014a2f0464680dd16ee009c02a865b0cba1a246e18669040a0024070808302c2058c042833f1abd03860b88c511aa2393a06ec2a3045a0bfc0528c8d050237b413740a5836a38346d882048143000460b802b001a2cbc05080dd0442089464683e1014a334c66e83db07c62ddc01783fd19aa337c163808508260e14335866f0dd21b8c37f83c1074e126421c40dd855a2cbc06c8c1704a62ddc12482cf05ae16a4163828f1b2a35ec036815518a203745e08cdf1b1219f434d80e0858f05c46bd8c5084a72cbc06c8c1704a601b459780d9014a32340da82ad17820c0c6c486850ca208141528e0919c5094e1248b2e829f0b8417c40a1801a000459780d9182e01c4015804719920a8c0c780a1044233741ed8cd5082619d43408e0300da2f02050c001199200345978c170056094c16382ff031e0a8c06c804b00e2011c0da82050d5e19446c587011c06103c5e0837918a2053c05080b884a70004664802b001a0bfc60b82af19c6094c163cc8d060a09be1bc8c5084a7063c1518071008e06d410286510e02105c66e40e19a023372000c02b0002094c070425588560f52129c22d053a094c32d81b91b59094e1168e1281c30004129802b01c230a41168b5d004e015432d8dc309b1038661480e118520a740dc822d05fe19e2129c00100560a740398047001a095406a80db04a609bc5c28c631a22009c0b8822d0e9e1d6402a8bd31a26196c071814d08fe1b7c20a8d1484df0a740dc834304ae08b43264255800200ac1168001005600341378307031e094c12a8b85004e) (ReplayFast.packedGroup 6 0x13b44db4d4386be07746c34d3387461a7268bc4e109da299a68ac337104d34461d183a69a03138427389d494bb138427684e714b9286e2528a1a81a7034c0494cff85d233f60b3834e99f7193c3a887150d8a0bd42f1854c88c7118c3934cf183b623e2677c61d06311a762fe869c99c7139c4724ce18c3e04a42474cdd8076026266ac32d13950e6e1cc839a918b0e8c2a542759aba09d2461c8c519aa230c27488d099ab13ac2788a4e918b13b427384ef118930a646b84f114a9251e614832d128d118e382846292470ca449148fd866a23f2364c4290b9d1b1e36386c90e0a18cc2ee84608e071c0c2314cd385d20b624d5c3351219251e19489469217242c18f89aa999336142a64cc587622d0265ec0f9004932ee3078a1699730cd447f4cb78652255a65ac01703f932ce195887299570ca44a64ca58c02190c31f4ca188a6009264dc129172d32461cf8b40850f1cf4367828691330d6444c4c898c2e122a2acc2250ab131f63828726981b0d646064c7b86ba228a62bc35918ad31c625c848a98d717c42f5848a98c703ac0b34c5786ba2292628c2c702ed313638284608d6f14e435b4c4b86520c7448d4c4188aa17da61fc0e3063130a6482833513c919c60678670984700840b344318c0210c260bc48902ad3046312860d13a530361ae88a69817068432f4c098ba61c72421c49f108530060d0817497a7129424c89d091330d741a8889897930c8c4d64af589de2bd2380c22d1b69194e20f86528dc71c043714bc18966073238cc3570e312d5e2d28b568d8713843614b2f866e2cba582c60516091a2e014868a977b0ab4711434389e60d0a5a0c4fd1681159e15c856688ff139c23f4bbb85c60d2a25bc643096d2ec61588d62974f10bc15a80b89747076c2a644c3898636625cbc4bd09192e4e0ec848097230aac10e4b8b837a086a333c6670b2d2e162fa8318846f08dc6d3405b827e016a5c0c03d022d14161a8850490cb0cb4453484d8c2218345704845908a13943f0483d90ca20f41d1884c94df036c00742438486036416b4083953a0e8c5374027804e020a5bfc55115ca1712068c521087900ce068803296f706fc0fd471989ca1c625b9c5430049020e05e808300a903160a180c500a92db6213851096cb168c2a283ed0b292d5e12f828a8943127425084a31525194e038804908e206443298172840f155c1034b4f89c2111422e465f8cbe149259fc5f10bd612520e6c61f03992c2e59f83f916151b0627086c0800b1bac3748d8b0cea00140914b458be217ac2484747853601c43a34b438a72152a5a0c5af01221032372c65b0dca0f02113c44308b9088e111822716652c3e0a08b0e8b5b0c641748370859f09e416743df8b5a07cc1ef82f8840f0a9410347dd8fd20cb43ee4b3d871a0fc259ac1c7042d2cc6229839b873617da054c0a9014e0e3401f8024965f0ccc195890a965712d42964b27809a04bc00c80b89643013c10c801b01712c6e39e87210a952bd6040836315e92c563058624960b113457dc61f0bed2be6263862a8a6313dc2984af78c3e122a57ac1771b2e1182573c0131c790cf603e807b06792b963918730916f01dc03d85ad03e60a3a265c4cb1b311d6627a875890f314e42fd85e4902b134c6cc47ab8f562d541fa8b4e8f570fdc1fc8be08f2f12ec1ec4767899a366225bc4b707b11b5627a86d48eb301f403b85a308111d36382845c8e9313f420447458b3616742cf85bc8e6f057c1a3473380d6055a36ac5a70da91cb627884e50f5d1c06136826916f51b8e5b6826b19211b5e36b81d703ba1df236bc77503b21e5a36ac07d00ee1022361c4a70d83111422f40e180ee0064008807901c11af603b807b00f22d5c604826b18151aee01380548d5b1ab400c812d026a1f5c05880af00fa01ec25f83d90c6e19041b685988d731ccc32746b78c9e1c542a546b58f560d9c3d246af83d20a3a356c3230f491aae6158c6702e22e1a02bc02700ae381439646a99c9e0612352c07700f213dc0d48184853f0a7c3a8469d8e06117234dc5f90c4a1cf4348c7210e3a176c2a6468f8562071410c468d855606f411b8218839b04a4226846907ae12420e5c1cb039a17da345c227036a077a344c34902d51a1615482790cfb06fc132467980420b646ab811281af035c33bc0371b81121e2298487072e17da339c3c90049199e2ce85a307e1159e2b3821e81073814041465f8e361d4a326c07b056602e22f3c5a30b2d172e325865c8a6701146ea452f8082009216cc5410c3a17da168c2d901560b42283c5070a4f0d441ac89b08a0f18642f780ff05f20d441ae88a906b622240f4831f10f114161ae88b689b30c045df44818a72153223fc4430932117a237c4f308d110fe15983728863190431f43ff8c9e195c2e343df8be6154a1ecc6171b310efe171834e874f1b3c390854b0bc211721cac2e1067d0e2e30f831686eb191429a43698e7a18921a1c4c108d10cfe30f8129062d0c2e12f834e860f117c38287450c490c1625e848e858f1a64319429f8e16117a143c4a508bd0a162f3863e84df1cdc348425784be165a129cdf10c49094612f834a841310d41ff405d80ba38fc1818caa83770acc1a48374837301dc06980b882cb06e40c68164837306e45d08195185906e60c9818f032e2e9a0b2c191031e)))) (q (q (ReplayFast.packedGroup 6 0x20462fd869b0baa174c664480d901a204216cc60705b13a8627c840c8d93355c23445b58d9216d42ca4e9f83de053a020c04104d9312e6258329063e26b2714c0cf1c511dce03d807705121dca74ec2391d3706f410b4e99883e05ca74bc41308ea05ca74ac07b056202e2749c41907120f02748c53b0b2d1e8619687a09d1f10840da82069bd7057c6f54ca9860232a2746c04f009a374e2f985eb063136c62408d611629172e2e5805884af169412b4c0186ba30020b1c50102c5338e0488db0919f338c467488786b2221a359c6191c4919e60118678880f01146e94005808a0012202c4070c7a1012103c5570d66081a745c5fb0e391a462fd86909d13138c3a84e8783d20be2742c35b05860e02138c07900ee09c2205c07700fa102a741c12b16893a0609583189cdf39a47374127824e0c6273ec12919c217d41c54e5f8ec20cac3cf475d866e0cb43ae4e5b9cbe33ac1bf8c669bc7138427687ae9b87187c2484cc78be617ac18b4c938416073a070c10101c1323e1768da2991b114c1ce4c4185d2367a485c61f1bc52136426890a904b20941968e5a9247248c4dd4b83837a367a16cc2e105b1173e2db8e7d0b9d28fe316862f147d2de630d8c4096e301e403d834e96df2dbc54984e914a92dbe27384ed14d1106e5b78c9304d63232138c0a71b8509b603e841a84d309a46638b8304da325a134cb7104d209c45bc4b7196e209ac6474e7f81fe06ca73ec2a9055e165a73dc35112f503ae075812c88370e3401241638836058a6b5c39907e12bee3018afb0c0639bc6b54e798252367c1c58e77856e086273aca4b06ce28ba57dc2e115f539ce19a833710091c0609f87009c3b0cd4191891a954f38745538a889ce3246c1b3891c99730cb465c4e0799d6327c1348cca9c0b381470340ed863203b42fb4e6f8c3e3102736c0f7004939ae17282e7004939a61758e689acb013c0598d6488fb120c23e85f69cd30bb40124cb785720862480c32d120126ae4d5832d196d399e04887489ccb04a41894e638bea0c52659ccb31a2b0cb468a4e619baa189272fc37706f2316a72ec367106d3766195890c99db216c2818858965f2cbc1bb837f18d12cbe676837918b920964128b2f1bb1396e59783350fdd246648c831f0642200a48cc83106662462704ce091419396619b8323066a1fc2652c4f71949395e07380e90bed26ae4d589f49b6313f40164c4b9896243257ecafd07fd359602683710625242e3058ab491f723ec6d8890a91f70cb447d4d179a2e35924c8caa110de127455b4981864620ca406c981093612a440649819302128c40548119312264424e88109cab04b42484e539c5a003a728c6370a6939360bc843e904b2cbc4124e4b81560dca724c9a103ba27b2723c1a90a6939162f78d989c87138427689fa9c83384417c4b3188a62cc41ce4e3f8646283a71ec4cf06e938ce1d18a748e97268c0ee89f08e0f1c1c3a54e3186422142716c0ad0a29389632184d11b311d9e32187669c43388427084e314a9388654484ed14c9387e38f848091a311144684e1d888a111c53e4d9b837e366a70dc32d13d138661918a2696e7186c2fb854116e5385e24d8aae9c2b128c430496990160c9c4b4447b888e046c23d4cb3996627d2708c1e303da0092707c32d13b92f261968bc89c1b0cdc42d4e0b93ea0c745174d9f8c3e367a429c45305b11cee254849b10a51b86370873a9c130c8c190884e99e30cdc41444db83ba33c223dc47b09b5381e55f84e1152923ce0ed88f29c0b139c26f8a8a99e333c44b24dcd86b23732701c4350cbd37fe2c188f89bfb0ca447c4df9825e0c626c2c4e709be2a0a4e0c4e709be2702384caf31b0911ee384847a9bef0d6c4ca4df18046115a424c92d066621226f7c0a107a937a61d18b4f18fa1542215c48f092210ac2884de7815a144a36ec6570db935ae2298d6a92270c8448946b985860d6c35c4de5858217126f1c4530bed377616186b88e0f1c1c26d4a81863a286221fc34f087e0d3252ec3291291293e1d98402949b297452784e909be2932527ca4f09c62a0234ec5d70d39258e1ac835b12c523ee191833511f5376e307860b14152af627384e11579376619488029baf137c5444dd58c1e182c515495986b625626e7c9dd0a06274a6e6c35b12c9372e1ad88ee9b930cdc40f40e1814e06cc0704d1b9b92346c2908c689b93146c28c8c649b8b319c68c851d1a3d370e0d981849b6b0cb46d8c31d065224626d7c0451bb136b622684b108d1322616185c495db0204576470d889a3222384c7090e191a5634a86990d8a18cc2efc5df05e930062758c0091eb07740ed88f4991312c46444dab8bc60bd26d3c03901aa024a6cbcd97157a13944714d9789be13ac46e4901866a240267fc2e919fe03941a74d93816e0dca6c7cd8f114213944ea4d8f89be13ac44f48f383ba23ca129c5f904a529c63058a709b13186c2fb4d8385d20dac1a54d6f9ade232c27488e29adf13c42758a6894d735bc5358d8189e223926b7c4e909d623324dccd6f137213c44504d6f89d213ac44d4a53950a138c5294d659516138c52b4d638c020ba430c85f691a3111c4c048cf919e137c27288d0919f2a0427588ce8e9b1d343934d51888a2a9e2218aa6910f0d741ad888699c713bc6714a5f89c213b452f4d4589c2) (q (ReplayFast.packedGroup 6 0x71a137c15f06ae066c1b3871904de3aaa4afce4505f116fe29c88c48ad70b8457d41db9bfe38344c585830932129c0ed85bf0ad615ec40745bf8af6263a2b5c8f903b615ac2bd895e8ad716fc0a78db30ad62e0a2dfc57b063e25aa0edc8f90b7e076c2ba84a713260c7c4b74993829e2e0c40945bf8932264a0edc4e70b7e0b4447c81db12c916862d18d6883b70d64178854903b616840fc8af28b43076c2fe864f0ea21c543628dab1745146e2d0851a9c6f116c2f24dff9bfe383628b899a9bff0b146ff4db394fa35660a781031c71338624c8efe95ef067c6d94673891e2bdc095867291130d6c1a8888896770d8c1ab89788e0717f438143e9883a0fa259ccb3b07ee2ce25efc7ab17bd005600a801f02251b9605581ac847b08f410c449389260f9202cc05908261b92650c5490b09323e3a885db0a9531e60748ca098a319040e44bb786ae0b1c38c4b6798f20fe45b34abf81ca059a555c2c3057e25523e4c6071cd617da333c4bd1c6d196605b82af0552199a1a2c367068a19641c047c78046099415a8b648b87007c00981fa8b6f10d42e143d38b4e19146ac415b8b6e056a197c2e105f20e2c0f8812b0049083e2eb85d30db9017e306860b0c1e18243e38abf1552286456487c9176e2774628885b025212e41978941041e2aac67084911b3e0c4c28583d31cd2017c01e8157177a092a628cbb7066227725dbc7c90c162b243078a190c1a2aa43e386091c1a2c9609484b914fa084c0a78b2508a60f4c2484b25807a3a8a53ec2e11b3d29de0d5802a8dbb13bc14f45c585863a1436e85c490bb0b8474348479346266421a897e8943128442384a9095629da42bc85d1d89035e11c80d6908f128455684a1094e29f2421c503086a296a39dc73b10be213c24c885690770ba4647473b90761cec423483b894a210a41cc8391076129441f4b1996322edc09f8b249633050c09d8b1895d717b42fa831695d32ba45758c50961f3abc587427586c6020427882749e07181c31f4f018b623a4277fc443074613b422e4efd86b63a2a77dc5a504be166a471c8e309de13ac5494dd7957a375c5494ef98c723bde31b84029ccf16bc7334ef58be617ac18a4ef181963bc21f4c38707d13bce2de84290b350b4e15482d2859f0aa416746a7838a08dc14746638d4e198a0e3c1c704313bc614d86748e57104c0c4813d08ea1cac00385328e5704f40c4855388ea001229dc4130e55146e29d85528783146c28442a7882e0a9c33a4005800a0f02777c4750a65015606380549ddb1a1c37783c48e233634092450988e23a6428487110dd53bae23b83c485a709e41694ee988ea050409246718b8219c26b8c4151ae114be200852e9c4f06f411c821880b3032402c47e79c4e12523f0c7e10fce12943f44ee785f23b9601e811290c70cdc4314817902e0cac19b89ba9dc716a416689968e6712f43994ee194920d9c5154edf944e0d9c5224edd92de0d9c4bd4e5d9cba20ca587cb0f164604fc5da4b0f828e2c3a4cdc9a7133612944c54edb9cd20e2a247c61f091d3b6627e8402902f20fc19688169daf180c30381bd03f92b660418ad89dab062423a812481a3104c0684057817a015a769c039022d1bde1fa8ea50dee1bc41f44ea587ea3a92605c35d181514ce299800500160f0251dca0f06ce28ea50bca3d06ce285a71ec1a10e3136262268d888f1b0cb43c64e03865a1e3a3c2c4f7035238f21a9c3530f160d543c24de3865a1e12412c07d00f636ca3e0c4e91c051ede19687948f630cb43ba47af814e06c2292c4350a491e9e221849b08bd05d63a9869702e91abe03b807b0d5d0dd626083748ebf1d7c25487b68f0f18b431787a686bf0d7c3d884df0f5d0d7e27184e90f810d4e1a9835f0f0d1ed631188248f5b378c3da84e30f593b4609783169d9f01dc03d83409d9b01dc03d8637051d3b2e27187c4965702bc59542fd80f601e417e4c0b89d6302a3a2c0b1015e01f403d874496572dc41b841a582e206921dfc07b00f20efa471c8d709ce238a4efc28f012b035404a499783d20a2a4aecd53007a3b0213dc27b1b7d250e42f8435107d23d61e684908e3f24144ef81d912b9075e47a899703ae250a31dc71f0a9518d631d8635165602e2764c21f04953b1e19687909657142c5954ec5951e12ac425485d894a12a442e4ced99da2182761c5a50a7e165a760c25f04c607ea75fc2cb052105863028160966b15a459a83090bed2cd615b8b349caf395c01240ed8c0a0c640768b05025d3af61d383689d7700e404c4eb985ca0be2737ce6f004906460c6818703222eda589c043008a01245894eb78c7a061275ac44d1d67187c09484908d9318f414644fb89f61b22758c7e906461f7a731cab310d6127454e42078bda398a0dac421036a0e1410347898f9a1e240ee879e80ab00a402a4eaf8276050c0a28b169d5b037c09141cb839609920c5c18b17410156118805488670ab42194389871210641e14eab85be0d1a5acc07300e22d626e2c41708422e32654c3031951346e321853491cb346c6e242b19bea09ec0e741c5838a0ac410b47e39d3a00dc0558dc0884b10941c983d48347068c0d087e28fd71fac472819b10c11fae0d181a10fd53a462d08e909d53186c1e885689d4f04a40ab4ea5882210ea751c0f300492e0e1708b831cf1) (ReplayFast.packedGroup 6 0x350228cc0450a6211dc6a58c471a9e146468345319a6e30dc69f8cf50a3301c433845098a120c8c18f89388a13244419a8a14878311d47234049809210846ef43498c3a05961708316818315ec18b82e103f9022611c81bd018239dc11e80891af6052c0b2830d86f20dfc5e1416597560ddc5d640c1847200dc2b68e390ac2030413e8ec2818308e401b856d1c7216940b28239037a00dc2b681fd01120f8402580c1080a085603e816d1b5503060de8239006e3b5c1f0808907b60f8c2b185710ada15742b08e3903fa0c340b282151af603040448197847206f401b856d03fa03fc08385750ae23b5c32384ff0c7d030617080ff00ce17dc548824304ce030403d80770d92394414640c18a2e03fc2aa8137009636ac05c838302da103c1a4803301ae03045d98bf317962f9c5f08ba516aa012401787468183030406180cd1695030633584390df21bec37486a1078606945ee8b5101822f920b2c30d006e08e42b681bd03fa15842ba80890ae215541f183db07c2012c0e28237042e36a45dd80af016e0a4c37f81071af603cc07f816b02ca3c6433741658a0200ac29881970a12059428e8bb4832f065c5d98bf317de2f9c5f084230781142628c8a3b142e126c56b41658a02059420a85b3178e2f342848bc48b67033c2d98beb17ee2ea43298be28b67033c20b85c11e261bf438985b28dff31e4333466f8a1a2fd45f88bcf1e2a2fe2298cbd517862f5c78a8bda861b052c04442d985b2289419a891485b30c8c18f894a82df05bc18f8335116105be43b83231105022611c80371dae06f43f18dc1014e02ac713861d01120c342ae8f0d10a630a2044c037047237040558e270aea02220b6c39905b103be01080ef0f91035e3d58bdf0dfe2d4a044c7e3006e08e46e080ab1c4e18742aa80bb015a029c7008d9501ae0f8476b81bd009620e41f183db0ada15742b08e3903fa099c170831701ca2cd40128d5718f20e0c33c839902de39140b6828d0c6e19bc28a8531011120e601b82391b8202ac713856107b61f8c01b82391b8202ac7138555017638046ca80d707c23b5c0de804b0ada38e40fe826705c23c841c1885305b219e4227839902de2d040c283e309ee19bc044c0890f562f7c37fc3fd17d9022604486ff17de3c7433546ff894220e2337cb4b06fe2d32335c66b0cde1ba437f83c308722fa42908bae9e431f8c01b82391b8202ac713861d014e3b5c0de855d18513c3e2d78d748323046c0c48191032a301263bc37f18ed04867878120834b33d462a8c2116fa14840d24f1f893612944994cdf80e601d466f4f1d8826105c2088d349e371cac67c4f198a2a00aa3ecc3350fb13c5e4a982c311ed3c562e08a7a9e27105c2e0843c9e2310847764f0f88ea3bb2786c14b1e17038c09740c5846603121ecc64107b13c2631684e30d6d3c1e77d842904ad3af639084808dc30cb43704ad58c5e292a53dca7b15aa2adc24c8aa09caf1a0c1254bfd8416092a5cfc5a50a8e09742cb418b8e56309a0c3c187031a06240c98bfc830f062c0c3818f1759062e0c58b9e9773395c5dc81871751395e0c68189180d391e75e815582aa00225d3c07b174d228645088c09ba315142a38ec48eab18143aa4c29809600d472b44db89b624340ec8dd0980330a427784ed119528364e9849b139520c65068c011062126c4154c01893a12a450a4a0d9052280c2518a0c8ce3105c33848c5954a129c56b46958c7a18dc72345ff8bfe1a540bb42c7980213ac163446389da0e8c23188c482eb0d740ba4c9384ba151c64941cf84ba073a088c45102213c1621a837f0b8d3bae12e8547039d26be316862f135d1cce21a85c681cf12f40948ea71dd601ac00f845501ce199c73c46a382521cca0efc6a303bd3bfe21483f09def0f4474c4e7d86e239f276ac61f1da93bae7538035022d3b5624882b795d60adc5c24201815e39a41004c49984e170462446bb83c207ac01242018c3e080476d40bd817a1aea484c337103122861b388b29047139c45047dd8fba208c19b88a490470cac3ee480190462004195890890470ca4199882291fb0cb447e4111811e0442370c3371045015e1fb805688f3183422385030c4a1b8423c4ec581ea041401241a5830e0692333c61b0ccd107e20f8eea8e570334395413d827a3b52068c0cd01a136263028d889c53105c71445b58b3e16d2070c10d01c13af6209817280bf145c02f423d855608f26cdc27d1b353ad60a58db89d3312cc75a4e9588e23a6272fc04f1d292136311884c96b301bc5ac4679803a19e2363c5fd0d8d136e17884da8b9f167c2e7475d8eba397a48cce59123138be27a8e2e841313a410446d9807a1b620d2c0bf03493abe1558e229d5b0634756434989ea3bdc29a416d869205b2755c0e502fa059a5c2c5ed1709293e27a85ab149d39161f08b40843b0adc10e4ce189d20e8c2528ebc8a4b13a42924c7d8a72338463e88c49c1b094c31285db1635382e10981ce9bff17f414f4135825e1acc09a41cd898a13cc0e64707875611a20afc4e502be1c1a688c4ed1a211b762fe86dc9b6712e42464af58746110c57a4bc99792382a3f1c2390fc536ae0818ea29abb0d8c04084f11aba09da6b4ca7f095221625d1c59b0b2a0ad42de4afb89f211a24c9c0db0365263e24880e31ca925ae18b8319056e))) (q (ReplayFast.packedGroup 6 0x19aa022c1630ada38e41338555032a04dc022841301ba107406f8477024501be00e8456801708e40de8037000a39dc2b68e390ac215746d48309061e3b5c13f83870b290016044811b047206f401b80050d1e07142b6834903f9001611c8d7b0176001c280802b07b6022408d8b97026e0f8c1f08037037a012c00285750ac615b42ae856103fa0d245dd8237042e02bc0778075001601bc1808d0c80eb01bc01780750a3a2b5c192894880eb0c04630406f88ee1422002c0bb07b602240038195026e0f8c11c8d7b07c206f411e8b8b196e0bec1e2800b082a00bc23b8005024a033c066868718b61cec629402f805e033c0cb402f882a065402283991876062c5ff8c150b8201cc6b8400b826e14c43e4800b06fe31ca005c423032a11dc00281250136032c343868119021bbc0b9400787b602ec09b83e3047235ec044811b07c200dc0de802f07e604f4005823d17161a3c10c8e77018201bc00387c901960ddc632400780ea0294068800706fe340a068c3791a19001e2108475000b14cc0038004814b32046368c7308420e142a940758312064c632406f823635ec03783c5030d01be17d8d7b00de033c0668c5b18aa314c3508e9680df35ec08d8ed5016e01bc07f89aa80df04dc20b82fb0732011401983c516b2062c36f85c10dea10f428b8513180a311c0688c38801702ec11c8037037a15b40fe80ff157e00bc1f9813d047200dc76b83e1011235ec1f180bb026e0f6c2aa85630aba06f42b681fd01fe0bdc0198191082e046c052818906f60334025800b05f608dc10b8da9015e02dc37f8515165d002e022839900de19ec20386ef00160f0c61a83f716b501be037807516b90e660388dae86f708e40de80370ada07f417b855d0ac63b5c1c340a586f602941c3c07d0bee0e64614437b87ee0fd45b1419187e60dec6368c830bee06445b3437b83120dec5c68dc5173211d409185f701be2a445af437b831201bc05f837b1a52348c2108eee86f701bc1f983f90ca634e469885f70323109c6b5413d805e0fcc1ed80bb026e0f8c11c8d7b01120f8401b8ed7037a04f42b1856d0aba15840fe80ff05ee00cc0c88d4d1a7632146958b9b0bee11d40c48385017e0fe40028d47081e35aa0c8c19106f61cac69783fd17390dee69283fd171d064663783fd16d504f61ed80bb07c608e46bd8089037a08f45c5868f1cee32dc09e8530805f0f6c05d83e3047235ec04483e1037a00dc025802f03220e1c1bd84131cee32dc298cd1d06f23212209c137037a15b42b081fd1a9a34ec6428d051a56085423a818901960e146a3841900090e1e11c80371c7607145c5856d1d8638e21bdc02f03220f6c05d83e3047235ec0448037037a012c121868f1cee32dc09ec387027a34841bd8c86827b0bec09b813d078b039441d834b1b4504f6067811b030e0f1409e841318ed04f602284070cea037c3408c3b027a301a1e2c07300e2307a121c2fb026e046c0de85550ada15840fe80ff042a2afc78e8bb9070e033c1218d491a6a1cac63f43878a623422121c075008a19ec20386ef01be0e2461d41918d1a0aac2b88242805f0f6c05d83e3047235ec04483e1006e06f402587ab0ac615b42b8855d03fa22c40178e35023606f40c682171b5202bc05b8bbb0dfe1454077883903221d1a0c6c41701fe155409b82fb042a2afc485818d078a0e2429d84751a4d06360c68c35185e0e1c20b818b186a30bc2e080cf0ded063620b804500e2063406f8671080e065e0668c54805f105c11c81bd006e15b40fe80bb01fe03cc71c82670aba15c42b1855507b6019c09b83e31af6022408d804507c23b5c025807b05a6071413f8d9b18520bec1a48215080a0e0c34481970a2e242c1e1802f00e2063406f8671080e030c5be402f831630d46178b5b019e00ba485c6eb0dd2362c37c8dc71c52062a458c239037a00dc3d5856d03fa02ec07f80f31c72099c2ae85710ac615541ed8067026e0f8c6bd808902360f8476b804b116201ec16981c51b3630a417d8349042a0e0c3448e5f081e10741e186eb1b16371c621813d1805107620e8d2281bb30c46128b5f01ba30f2458c5b11d85048e77681228e8f01143388746907301cc0388c1c8183186406047ab87c608e45c5808902360f6c0de82191daa02dc73b823d1af61eac3f1c515001d05ce022842108ea05cc7788c6c8f9331641bc8ce8831730840c58bfa8f57144c597474799ee341c3958c5c8e771bbc74a4713877e0dc237ec32311e11b9e15f89a481771f8c01b82391b8202ac713861d017602b40538e011b2a0f8c6bd808902360f8476b81bd00960f6c2ba856d0aba158437d8e3903fa0bdc18b8b351852355c1cc83831ca6099c2b0855d0aaa1434250859504fe19bc39d86e71a0e1bf462d46e78e2634f46a78d2d0b821b9a389c19519da04ec63a8713190d1cee64086fd1a951c4e14d80488dfb04ec67646e78a761b9c37486690df200247528b94883b01146798b8d1a6231cc14d841d0312037237dc61f09222d142fa85b28d4336347744439857e0b144d144118bf617f454c40878c1a32ea017c02f08220fdc21c8dfb010d19be039806f00ea2dda335c0c3019a2da2329c385009116ce4858e6e8943128439d45319e36317a239c47508e633da077c0ef1b45146628c847514f611cc67b8d390b82) (q (ReplayFast.packedGroup 6 0x1c1c19247818d821e9c554476f893628422aac555094a385a3b1c35b06a225da3a3ca5f14a2138c541473b8bae183c3058ddb13fa34cc51146878c161a1a39cc82d0952281a395ca9b095221a238fca9f095221b2388c35d06b621d237fc35d06b6225237dc32314391be651d84ed14020d9c51a46f78dd2078c05246f58bea0b9c72a46f19442129450746e985f2042410b46dd86b639ea36cc35b06a2259a35dc6bb11b213b446646bb89de13c452b46a1866e0c8c41484ef0fbd1a7e1b38a3b094a290a346c2f90b863b92344c03d03fd18d631a89f909e222b231ac4ef09da22aa2e0c63509de1702343c60d0c1e284a33fc32313f919ee33d88c909c6236a33dc4f109ca298a33cc4f109ca27ea33aca0509c627e2339c5dd08b919c61a8835b12e919be0de82188cd70cb44dc45bb8d1e16ea20fc41f113a13ac4e146698be625aa326c1291b6510de31b84368c6b247c278887c8b8313b443d414b82962e121b5c59706d63bca2ddc21905560a2a2dcc2c31abd11d678f84748b670cb448445ad89ca13c4530459b86ba22122b5c12b12d5158e25e88f48aab2a5424f8a7e8aa702b40d8453b86b60d7444945338a6629e4251884a8a6712a424d88548a63137c2738a848a5f0eac1184519865a273a28bc023002e07ea198c9ef066221b20e3caeb038d14266bc831289f7239c4cf808114d9132e479890288ef0d7445c4475924e127c49541b9802e06e2209c10f0825115e27c843d08d20ebc192443d889e0c9221dc35d111110de31e8534884f109c40c84a3137d109e24d84a91035108e6b4849b09462142210c421155e12ac42c4421893e385220fc4ef1045107608581d6882b12d403581a91d4d104e07d8024881f110c36e43fd9c5a29da093c2ed024d0fe6170819305f10a8622982a087ef039408943f587da3be21f4c4a9060d063627a818c878b16e42dd80b8836b34846858caf193e06d468743c381022ba21e0c63d05210e6605581b081af02b40d6409f81ae04fc04f8b0b07ea0ff4584428985ae0a221c4c28b051e035606a82d6870f082c012404d809a2e9a1c2c04d0df50dee02685b2842b013410a4375809a1bfa1b4c04d1ba10d2602686d8867f0134757432f809a1aea192c04d1d8908060268200861f01346d54309809a2bda180c04d16490b4e026832e8553013463c42a1809a2dca14dc04d0ce5056e026815a852b01342974041809a0102149c04d1db50a06026863484db013427d4243809a3a8a11ec04d04d908e6026856a8463013465e4217809a39aa0ebc04d1cd1072e0268e108373013433c41a5809a388a0cfc04d0c99065e0268bbc832b01340dc4193809a1ce205cc04d017100960268024832301346ab418d8b5e3c0a0c5c0cf04ad061e29c86111c3d058e31883a302c605520b9c4ed074633840b1c5d50bae1d342a541559a220da209ec4a90db9049635887150e52153412685370b2d048e2d78091051d048600f8df082370d4402440ef8a7218ea06ec5db16362c52068c5f7019f01340cf40cd81e6032e0268e40818318b46b340bb82f206b2059c3af15f5029602681091cd9028e06d82a905ad027e59c8b06813b174c2ee83068137110c6ff40758b623222028c62d1d11013e04885af0521013603a83230f4601340278313016616b404d804d009e2e140288075066a18246b2809d01fe041c6a9809f0f7613bc3b7409f8ede0d740e887bb0f7e1e0424d81ef0d361f3a04ec7a100e90146028804d097a370a03ac0750fa9026e03a8763066e1f5203ac04f009a01d42c187a3063e1e02044cca917a101d65c28e8d1ac63592037c2311659012e2798374809317ec35b404586aa0d5c44b4037981e0c0c5d0402f8b2a166c15a81ca80171864265400985da0cfa003c1d70e3d001611c8037037a012c1f0808907c602ec09b806707b60014149809f0146389c74e85550ada15c42b082fb1c7207f407f800b157e001c03b828104fa00cc39c83f3070605b4004802f08ea1c441e1402f805e33e41508cc2805f0a5414d8cda8013028c04e8009008a33d414a8cd880131bac3748d8b0df2371c624843a800f00dc0de823901760f6c00282931c4e3a742b0856d03fa03fc0448abf07c604dc0338571001638e413382fb0aaa028c04f8d7b07c2001c01780091a7e34bc5ce81550089002602480df1b8e048433f8d25171e19a40044049987630cc1e08b60805f028c04f82a105360124037807508ea00ba03acc2105a63052037c0df1b8e048433f86810cd21a7c0d282d316ea002466840498092371c34386810dde1a7c02281a505a63362024cc2705a6306a022c53b0712349a017cf110249002e17d85550146027c55f804505420a6c01782d319e6340c0058c24808b31146a6800b1a7500be6728c1919ae002e06f8120800f02ec00282931c4e3a7411c81bd006e15b40fe804b0429001611c81bd000a39dc2b88e35001602ec11c81bd006e001473b856d03fa03fc07981071c7215842ae85710aea15546d482fb06120c3c6bd80070a0200ac1ed808902362e5c0ca813707c60f8476b804b166a0e1c55f806f0e720e0c022803307e61464092867f0d0e1bc4377841f005e34c420983e91a4501160de856d03fa041c2b085710aea155417d85010056046c5cb8195026e19bc0228243005e0634024843714f6) (ReplayFast.packedGroup 6 0x11a208ec1af06de2c3c72e850f19da291463484211d62068442f404b85f20b942fa811d068621d405380af035a012c2bb83e11461047617c804502391ad6412815b0445047635a85f50bde04721b3c5ef0bea239c356842a823b160c0d7862b1aa610ec1b783db0492263c099850f06ce239472d84210a1e2ab41aa811d17b10d9e72e8e7506ce128c19384ab14211ad60d785f50c56043c04c85831aa60dbc23388e7144205a42878ced1cba30b46348b8902e23ac2233c36f0d69011626084c708ce15f402285810c8e16947814217905e21ca022c3e3095e04cc26384c105f2043c10b80a70156379c2c0849705ca354c2bb821f04960af402242178b02181c17c8467098e1304323810f0126354c21d84af026606bc24b836f05ca15dc51880af016e144c02282bd04962ec410b882f0dc5085e6db8366808b10ec0d7836f042e29ac1b38045105e204a33cc2e307ee10fa1b3ca3f1cea20ac45a83670cf109be0b18892828f027c13788ca827f051c5eb813f166d051e0a0814716211ad635681af0eca1ad4417426f946627fc1378a64944336e458746e3902633b43718ccc905f20bc0a1813b162120be5d6813f163d085e17182170f8e28823aac5fb19910fd64338323105d0ebe1d783f50ea9059e0b3843e948b143c6768d1e94630b547644a259aa237fa1eac3d507c9211642289a2944718b404e8a82944317cc38b8216943f0e8c7844275959a29d413a88ec943b099415a484594e62a844758adb15ea2ada3f2c84509de13843f24a1b896a239a50acacd14ea2b746f48aa49417091c1f24a098e8a0dea4c6c545044602d42de471787da0c422cec5450b391b0e1f68ae312d229d429287170e421b3c3614969952629a4567846315a51b0e42186c30902219a361c84309022b0c56786c31531250e5268a3f1cc21cec39e872106c619c20cec19d134d09d63168274921721ac54e84a715a52316462887291a32a5c3608ac0878729cc56d8adf08c62a821b1c4810a9a242c54f419d91da067453a83630785210e56386c115391a1e09e85c78c5e29121aacad7159a140c55c43078942135404b8a4d04d2269c3438969060e110c468898c808b28fc1aa804515c628242e3894316322b5c4218acc94131cbc7458adc86ab27f41b1835511811ba637481e5014912562f785f50a2212523f3ce4f0fcd0cf62fd85d085430cf41504045808a2cec45f448b892a0534245427786c6020413b42a18a7e2de41508024940f2cf45d14a058a7e3622501c07d07da007a0a4c1491c251a2e5bd82228cc7198c34542b59de6165a115c2b504c9088e2cb859900fa033a037c06f04462ca41158c9680df329c0378c8a8ca7194c114822d1665194e5968235194d136626c830305fe2f5a26cc4d9195d0a962ab8652853b0a7415282a3199d27f6343825293f3008400b8112833b21cc56b819d11d9047642f811d143d278627784e111b926ce17c803d1aed23561e8861b0dea124417c84551dc9118e29c8462918f2a1c27288d48b5b16b4463497d89d2360245dc8d909ca2a2a45cc06b13650f7e1ef84f11171222e44584f109c62242445c88b09ca25f245ac8b509e2138c45d48b59462139445a49bf914e13bc4e549b990fe138443e493d9102139449e48af841e094a455c1290c3e0ba4620834f0416397c15485628cf319e445584e3115d19d67218674936f17e471b8252923f189448f873c93670f942d78577084a100a4d2c5d71bfd25de306849f04a51cee39d825292eb286c50448cd8e7a1cfc39088cc92e701ec4b8c077014e02bc146c2d70519259e2a585e108c124ae03d8077051d223e1ae835b11c2126c44748b79536126c558489b84fa1012425c84b1b0a138455d47ab8b56133c2b683b3149e35d42128dbf07c90f7e44d84e3113d0ee63d589bf093e270a12dc10116e2096c19243ad83e622dc1ef82f9075a0ee410b491f8d9e1e9a177c42507c9096e177825b122b2afc1a747db86ba0d6c3ed491184fe2eea485c5e1060d242610b82f88147013c0518122847b2d0411e8e6691eb0d441ad897091cf17bc37a83c9042d23861ae835b111922a61ae83511151033617180cc82e712940b94479893e11e2062c029018910462fc8410850f139c143415f8c5e057a180c61b060123362fd8c8e8ba318bc5db45cb8086172a107c5d1041d23261708ee6868b0d441a245338a66398a45ec2e11cf122e627289b6916300fc08c447786a211da456c35b06a225ca44ec35b130922561ad835d1115224e1ae8351116922261d48d74811716bc0458ebe90f7029c05782d490eb20e41a14713815e1c4a436c8e709ca2b1242cc85909de13844574859940a1394456484b9b0a2a32307c327106104f612985d70c1e20cc507813d116520ae4158252803f085c00f483b864620c23b7c3230edd1ce61918738853f17e438e873d0c4a175c307829f19e120e61d58412905718343078337105520b6234844f082520a61ac8dca90470d441ae88bc9037278427389c4803f090c00f80ca8fbf18dc14547d587521bda3e7c905094a23fa39cc739094a12ac414476f8f9e1dbc50347cf894a127c50147c99416126c50947bf8f7e139c27788e08f7f2a3c27588d28f771eec44e84ed11351eee27784f113651eae252849b13991e8e1ac8c7a8f43038c0ab47078992))))) (q (q (q (ReplayFast.packedGroup 6 0xf941e488b88057011474382e503d200ac16685a91dc60a4412c857300663b22015c039027a01ac02281e9020e3a1c2f985ef0bea099c08185a50d5e058c00f824d02e215dc341824b057a025435d834704560b1c1cf838d140e16542178c710056066413a8add16862a943938d51189909d65238345145108ae1a38a3f099e10441b78137058e0e7c1c68a070b2a10bc638805704ea1d4411588b70e462d0a02bcb871a32344c02b8b36868f0e4c1e38ba2858f133c1f242758a0a126c23b422b86461f220b8ca3f05b6228476f86f90aee0d7410f416393be0a2a09ec5810072040c022813d0b5e1abc00f8e87075217cc2fa8a03073a0f1c1e58ba2827b01140f485a5027a0b3477182910ae600cc72b413d807201142d281070c8e026627f8f02808b00e402280990206280c3ac813d003e078c2a28162828f278454484e511ad02662be85830132386456e40998072041c35d85770072040c04c810708760dbc2c1814703a208ac0b885fb0ea21c8c6c38755090217542f1808304a609d471f422b9cea3b8429c87550c5e0c8c4fb41478b0600e42bb85fb020e10ec17c82db147e1d44391870b0456051c4b3827588b60e8c13a88790cfe020a13aca710106184c4ff41478b06051c507422b8e762a943608acc843f17ec3a887231cea3b8451d8dd50a7226dc5a1414786462a92022c583008904f617c81030bea17bc2f9813c808b011401c814703da078c50185a302c6151429f824301e601ec0578581131901160a3804503de074410f843b0aee2b542088add11861d443918d870902020a10fc045028e07bc1b78cdd043e05c421d822b0aee09d4191897484eb230c39d422b808a051c0f7836f19ba087c0b888c303a210ec115857708221d4439184810df6129454f422b9186204210fc0451186051c0f781d108763b7c10f862f147628d40b98a42843f3b7c20887510e4615dc2408ee082e318bc57788c1146a02044bd41638b460c441158594828f16040b18e75008a00e40a382f90be617bc2fa810306de04f404c821f0a1e0d5468f8b89133629d404088ec82c7011401c857d0822051c17c85f30bde17d4081843b027a230c04c816302e21dbc10fc06b05f20b942f985ef0bea040c2bb874508ce007c1e4848a82e328fc21d87510e160dbc5c384fb147e38fc38186c107460c8c4fd416382c61a7c37841638afa28fc208871d0e7a2c542bb8ee0828f0be401c8103008a125c0a984bd0be617bc16d85f50afa058c09e8e7515aa238c208843b06de026431986d1028e0d542878b8918d205c447641638be617bc2fa843b010e04f44618a3f04a5051e1a38a41058e22fa09ec6071406168c0174045820e00e602280391aa607b433c411984ea269a06bc53b112a058c47040638d36288a01cc5830dc604f40228583043e07a4458811900723c3c03189f91d0e0dbc1e08e7507d204cc41780d707e2051a1f4c2e7096a04b409f43c1827a01142c1821f03d222c408c80391e1e018c7438581075a0dbc2d283c102660fd409f8edf0df2108c1f443f5827a160c10f8e870b0201140f488b10232018c01c8f0f0b4a0f04099836f092620bc37c83f4892714ac2948f0287eb04f42c1821f0b4a3a1c24b8581008a07a4458811900c600e478783c1075a3b7c1f4c5770c1e3b84282846311250f062f985ef096a1bd41e883cd09262e8a10fc5810dc6087c022832110b10c9e1908830853f2ae4552840f11d9087e022813d06de087c14f81d103de07b419384110876091c1e081991c9e034c09f849707ba1f841f48ad5134e211438e86db1d090fa6043869b0d0d0c9e21d88a11dbe39d4211881109ca13bc545429f808a087c0f781ed03a20dbc09e84b5053e23541938247027d0c9e208843b1dbe39d4770860b09021c5419386a10c9e33c42ee83e8843f1b8c02280150232018c10f803911620dbc09e83f502661f8c417421f8dca35cc1258577043d1f8e21d87e10df2183e2bb860e8fc3168c6ba460f9cea021c30785dd07d228ea307c60f13f90fd608c8063002a12d46dc88d5161e1b946b98ec8827b160c2c0813c878336e4417429f93661ab407188e7026104f63f181ed03de07a40228577048e08ec33c81d108760f0472e836f0fd60fd414f883305ee26cc09e84d8853f1f8414f85390eaa13ac430429f90ae21aa09ec3f506de39743f5843b0c8e181c24b829f027a13746db413d8eaa04f429c886a853f230c14f883f10d6118c42743c1835e0bdc4d983c08fc701143f181188fd706bc3f58af08fc7018c6a985831b7206bc1e086e3930221ca233c5111b2202dc51843c186de20bc1b3c3371ce9027604e88ae8097064443a4045809601140f681e30aee160c12382f706ce18841e08465098221d405887e288cb17c43a281908783181c06b83c11072029c0d643c1898237bc1f243678982113443a80a70d5a06b45878764823b14e43aa404b808a091c025804503c60bdc07d816701f606bc1b7846708260474098850f161e397467687eb18d104761d583c907c9012e1f1804b08ca03ec26384af008a0d9c1df811c86cf12bc025846501f6131c0228467023b07b430385770c420342025c2f7008b0be42fa82e5008a012c08e84f310ea029c76681ad0a69047617c8d53021e01141b38133009617d43158583023a00cc1f082490782) (q (ReplayFast.packedGroup 6 0xdbc2bb84f704420914123823b0002165431b8535025a05fc0bc813f106600dc02e400188d613dc02b809700b6123409f804d1066368c0008037806e022474986eb0dde362c3328ead02922c4202dc0eb0d5100e673a8a3b1cba12a40b8402f805603fc17b85830afa17cc01585770e8a1bdc01785a5068e087c086824f06de088402d83e307c209241208039132e16440dd8e75036a0c9c43941bb86de375441d81710369016e2f9802b0aee1d1437b802f0b4a000c10f810d05ce093c098836f00b639d4439813f092620ba02dc83b1cc21cf468b805b0d9e1e9c7188a0e805f00ac2bb85f30e8a1bdc10f810d08220b9c127813106de088451f802f01ba39d471081bb07c60f841ed8249048206d42998831101a2644044835b058637742ab8ca2837700ac08685770be61d1437b821f049e037473a82e702620dbc0dd8497027e21ca0ddc5770056093c08685f30e8a1bdc10f80dd005604342f987450dee087c7108a3f1c1235446ff81bb0db1037641d8a3f01ba0c8c33a402f8056000c2bb85f30e8a1bdc10f810d05ce093c098801705ca0dbc27b85b100ae025c017826107c60f841ed8241007216446d181850332099473a8275101a17144c8427589b209a44b64265907628fc1b780dd09b219d2130c02f14620ae4125424f805603fc01580030aee17cc3a286f7002e286a10fc3a90b460fb476c42178c4a1cf4390855110d107a656684e1154905c631281710e7906ee190818386a220d200ec5450b3a16540dd8eb68007160c0018d53048e00ac17183bf0dee03fc08686070aee007426a862100d3100405083e4803b000c6a981ef077e0b8c015810d01fe1bdc743801d16ca091c2bb82451b7207441e481830b3a01a4130848d1b2206cc1b98b0f03d2396a0c1c60705c6151422985f70c1229341e48db916da123424b8a151cc2018c39e87210d9e0d8c0bec89d0d8237da00ec583000600ac17186070b02191c673834d069605f42c4863e800700ac001801d0dee01ec0088019045618f4111408786a225e200ec58100062d94015801d072e021c00180170042008c0c1401d802e008401180030056151400e81838b2a167431e85a504ca02ac04b818283d31ce443941839b4639fc0c24069821a15141ee8c8d01fe135200ec58300560e3410f80030aee191c086838306de088400e81e90b4a01a4781868303060a4412483e5092e085c73a83c312d229d421a8d0d195a32747478d1c842f38fc730873d0d9e37543608a6702aa2b120b8c6cf1dbe28ec68886c114cd007601580ff003903766ea8e6104a61cf433888ad1a2223d200ec02b000615dc1c6821f021a293451f8017003a0dbc11080dd14160f9417c824105b6239c250821703690376015838d043e15dc06e810d09aa125c2a2860705f20e6c23e81d10c12250c0b881990d850376015810d09aa0fbc010812d0929000e0158003010e10b406e86f700f602bc115863d0b020db2115c0ff04e103762c0858301b9087e0f7851a81bb000c0118567085a181c2af8d6d07920f6c310824b05ee0282043c07d07261bda001c02b000613f404380dd0b4e102476c80770fa903762c180dc840b168c27e840b19c6047e37b854501df1f1c38b40dd8056000c27e86070c8e36da043c003005601f41f686f68007160c001405b947e08ac1a88a3c80b32e8c05b8a1c80af02ac05685bc807f033c2c78587015e263201cc5f50be600e2001c02b01fe000a01cc39d0e8a1bda001c58100063a1c2f985f5043e00e4015803f07c209241ce8ecf0dd100fe323810d1d0e17d417385ef1caa1284099826706de1694781818103062c3c72e8056805f0abc16a4003807200ac2bb800307c2091c17c85f50be60b941ce87450149000e2be802b043e04342bb803904420f941cf8ae7007e0eec1c78391070600bc122823b00061ce4462400383a20dbc02d8d0f1a26346459b8ceb195e0a5c001846b0266136409f883280073a4c02c86ed000619446dc84d90409016e76f8e750aa23584730402f805604341b7860704420be416d85ef0dea04b401784a11626162466f80871a1e2f5c6898ccb1a32327c59b813f083206dc014805b0192204c41b80590b96196c127811f0dbd021e2088edf1cea28ec50b8ee101ba021c22180ee843f00e40158275043e1bda13ac07b0022006405380af01620384356827109aa18f41b68de1167e1ad210fc0390056151408684d507ba323201cc02b01fe00e210bcedf1cea28ec10f8dd502aa23d201cc583007200ac2c88ee303d2164432385a500d30a3c0c18f02807300ac03e86f7071a0434303806905f20e6c01c8a0b0c4e135201cc6070b1a00ac03e86f700d20e6c17c81ef021a00e410b8db91bc2123210bc61b0c12120c2c084290b7a02ac0d98171892e07441b783e302e2250c10b417186ce397201cc38d007101a62c885ef02e21bd42c1802b00fa1bdc00b838d021a282c1f28069049215dc1834171805604340b8858309a908ae52d8aa914fe2ac42228d3282e312ec3718337064228ba032c06502cf06ac0ab416390222a6a031c06304a504f61ad835d112d02561618d5c808b18b450c40398c2e2cc2015c03900560efc066802105c6059a019c98b1546295c2dc8a8a805701141d68583008a07a401c8103027a00ac0c684f51d9a007c03584cf0752) (ReplayFast.packedGroup 6 0x1d40f1819b809606bc0ce417d81da17dc105846482c71d4c32787050e2a153c2f0853908c22a720adcab3153a1264569413189022b62097c76d0ec21ea43d987cd0f8a13c40cd833c825b0d741a888be825725fc4d0898908c62672019c03310ba0002056c0ad07a900ce2be803280c708ec031411f81d60142031c1ed03c60b84303861f14120c6418a854502561c4c0e5404d82b6165a010c39514fa0134389820d004203341b84051819e03bc012404d82060b84303839514fa1c4c10580cf06f500ce2c085770002014424b803300c6053c0f181d1089a03ec087810d05c22c140158545019e18f42d1804d0f0e11a421d839f0ee21cb46c387d080c701d40f18063000200cc07d80eb107200cc03a81ed03c61194028849700c611bc21040eb8e261d140978cc6810f03ec0878607004a10044164063820e00ce2bb8032806f078c0a7403380a2125c00082e10c0e00dc1df8d5303a2078c0f680630846187c50482a90a6e151406786f702563a0c67f8033091e0c641e685930b1614440028d7d1bda2c3c3ed87e510d204b442d40338002014417080371aa6018c0e889b319fe0934019861f04760c62031c60700020b840288037077e354c0f181ed03a203fc066854506f633fc126803300bf280c5b2805701260ea42024033911e17e445b803309362ad452d8a1f155100de028800105c2181c01b842300ea07440f181ed141214dc2a28a3f00be007437b875f0f5a1b743aa405f8c0e0004028803708460b8403a81e303da28242a2805f0b46004c015405f887628fc02880870e3e17e43a88723066e1cac42085bf10a1004e009812b071608041b8403780020b84303810300ea078c0798037072a282438980ce806f03cc03a81e30206014424b8555006e18dc31e852d00be02d428a405f8a5a145405b842f07de19f42ce4037892e00ac01b8a1d016e2e8c2128a0a80a315dc000805f021a0b8403183bf1aa607440f181ed01f633fc06781bb049a2c1442686250e7a1c8435f821700a219ec394888a80a3189439f85f90d360142031c05f000201d40f181ed03a20434170810701f6018c0758b050056033c2d180a7015e1c4c1af81ad05aa12b472d40eb909a18943a186570e7a1c844368551014a120429b80eb082603bc33d888b03be16b2075c76b09ca1f0a052c54d0e2a1d0c075862480eb053c000405f8aee0004170805f05f2078c0e8810901ee181c08f83bf014a033c1bd884d0c4a1cf43a186cf0cae04c4468817d02c61d1c120807516c904c6390854d0aa212042ed85e1073e04c426e820507da168c20141318d9e117c098411f80020b8402f82f903a203fc115801d85c20be40f1810901ee047c2d18759003a03bc0524241930a13844ca422b80c608146d8874680c7018c33885c704a6182c431406380c617542e9860b0ec61d52031c6250d361cf43908062840b294c27084ed14c103ae305860d066e2152031c67109021d8a02fc57700be09046a981d1040a018c2e9860b0dfe08aa031c62501d6018a120c05f087628fc102822b8bf21d44129870b0c162b243608a9e840b0cdc3f2405f8aee0004081805f1aa6078c0e883bf019a0b843038cff049a15141bd884d0c4a1cf439086bf042e018c10287290455058e03181630ba6269210bc53b09021bfa02fc577010e28fc21d80010bf218cc12986d1042e1764426860b00be0e5452488e906ca1cda10bc43b119e17e410b873d162a18942e985d70ea218cc3858699119e117c4698a85147238f454742178d9e1c743178216810f22ec27780868457231c27784e111b5081610284ef09ca260a111c2ef0805047e27e822b023d085e31685dd08be28da102c88d09c222420efc3fb1aa906ee1df84130b460eba0dac62d159906766b7819c82ff169c1d88ea082e31fa4275885e82932d041cf8b4280a329b4562899f06b601420a0c84110a205cc43041319dfa261a096c62d0ea903ae39e853b1d7a1bfa06ec0eb087d027e755843e81132ae44398aa5093a022204bc09107523c3a044c8ed06ba0a7a043c4e111bd01761b9834a80b70b0c4c840598a0a09bc411404d877e104a01fc35b010d00e60ef865c806f01040158058805f05140a08bac8057151c00ec0cf007e01ec1114003814202d46f740018b020004171860700560efc37b85830aee000c3108401073602846a98e4d03da07bc0e880ff1d0e043410f801d069609345058497005e21cc6ea82171cc220f439e86bf0e5220244058155101d00be505849703a200ba00ece4b19ce025c00e402f866e2852001c0011aa600ac00182e301fe36e472684b5048e160c58786e28003160c015802f021a03dc17c81ed03de03fc74385770006000409880390dee01f43ac83bb006d00e607f8621021a0be40f7841103a23a1c30384010736081451f80dd1c42269c1ad87530c9e1c1438a8add0072120429940398902210a01bc03706de091c11d8039027e09944394039806e0dbc24b86e3105e05fc51f809f11ea0cdc7108a5901362952000c02b005e043417c81ef01fe0dbc2bb800309ee000437b807900ee1ab43ac8745030a17c42f587e7096a00dc3b283db027d00de73a8dd500710006015802f021a0be40f780ff0006181c22985450bee182425a83c9043e00e4505838d0056000c0178e8705f203fc07b846b03da))) (q (ReplayFast.packedGroup 6 0x28e30f8001024e2e0203fc32d0771000e0518cc50146000c2bb85810202000431180e10dc20cc440b85390c1609d40858497095e1894052873d0e860744379865700fd042e085811101530bac05441118a5e09b2072c1910e0d028e00080a30c4632cc2d784f90762102c03584c908d202cc07a85f10bea10f4197820b04960ac420640a3800615dc0008c0d019a074433580a305d20072051c5fb147e1d543a885e30a721b1417a89ee80070004311800302021d7405183b70756107411880a98416078477540a382020d0c2f685f10bea1144227810b070e03b2001c003098213cc000831b076218ac78788b90221000e27985770002033413281e103d6028c60680028147188c5e08cb2800707440008003073e361c048c62d1c1d000e26086050686282c2f685f508a2000a027c0910b4613f40518123009e061412c825d01ca0b5c3a480a908190d3e68089c113850d1e1e58346869716141e783e4866f0f745a0426396ca179c13180248647008c65a41a5834a21e2010c93d09d6008216cc35d06a22302163c2e30616308c15742458c5a2502066c2c7048a033470d41ad866e06b2163c0cd00020914311814f05b10a7e1058d9e819b08240a78c0d03c6033212ac337066a1fca066c0cd039f0cb44de41a585e61d52066c0cd034a19ac27484f100020cd444041a58412053c066832d034a073c12a849f13a5095619689e6839f033419681a5066a073c12a890112ee18b44814255865a09543168581113e27640d0832284ab094c2bb824e839f273430682530c5a27520d2c335065a09540668209039e069413787cf04233bdc14741a58412033412a806b0d460e642a987af034a03341968306839f09541968623042226ac066820900d61a8c1cc85530f5e073c0d2ce99079206945fe8324839f1a8c0cc89c30646160414f40cd819a13c427681cf10ca041c46c41cf8c4607b43ee40cd841203341a581cd065a041c31189ab0aee041c26289ef13ba0b1c1cf81ce819b0824066814f0481033619680cc869b272c5068210819b00042bb85f91396277406689ee8697188c0f68cb2868b0cdc3ec41cf8b0201ac279846907fa17b42f885f5089e1d14192820b039e092c042831484130d1470e4081810208221a2c62300022f2219ec5390e461c942ac8480864f077457643238bf21f0429285d30ca908461d18210860f279c4e5817313790bde46689cb074626f204ec09d114d0bbe3f788211726201a173c00111790b960008b82843f150c10f42cd8a8a1c5a059c44f01650b1e2fd8f0884130d842ff41878bf618ea0b0c49d081d057e2fd818682370d5c0af40f98c5e046a046c8fd124501fe2d281611d9a1ccc2db82bd0b620a4403f808d04120f9c2ca80f9019d0abe77d8f0707e10a862d2825f04ae0f1415a429f93c605cc4e3428f8c0a113430f81291d3204144b583c903ad0a36498894902e62492144ce2d14dd09d61968dc8840b08142dd426f866a1ec2132c32d07bd073e10581ce842317e4108873d0c4a174c34e42118d9e0842130c32d084d09560f18d14849f1834305851884930cb43dd4247866a11d2122c57d03c6090631189aa845717c4334421f85d6382a10dc44d0966187c094842a842f18bc48e42118ce61c72102c68f04220e220f7c0011262126c49d41e3829e078a0f6c0011ce5078e0008e1c83bf0c7c51741cb866a17020ddc07b04e218f44b841ad866a1ff20cec4391e2d066e2b68e3882fb16941504131814e0b5c767412f80ee029c146412b80f601dc05380af0511047e00086070da50466000895c81df0b8c48a40cd8c5a016a044c08911ba138c465408989e21394532407583b21d52031c00104362e2c75c405f8896192202dc3a30d6d00fe223887880670be40f28412802f005c12a402b805612ac24f87f6805724cc25187fa8043137c43f401f9372139427789288027170c34540018aee160c000814f00c6160400983bf007e007c10f86f6803f004c00080331d3e21740a781ed03c6074417183bf007e06ec00f805f0199007e208813d07ee0d3c12681b5028e269c08c805b04e5007612f89148027004c000885d007e160400e40138b020004170803f0b46007c010802b00ea07b44fc8013022500de1b8831680570b8458280fb021e00aa00fc03f0b46000442e8033006e0224079810300561d14077801e81132b540444037807e000442e810701f6043c01b811e819713942e8403f8b06032c01f8d5303da078c17183bf0dee181c000812b0a8a0dea095c0cb007e04346a981ef00660b8c74381d101fe06d4710841102562034299835b0c9e1c542408adc8257388408c835b025504662088118807f160c0658001006604340a781d11d3e217401f41198c9e289438a8a9d09022a6201fc03f147e388409840cb8b0600cc0658d5303de04bc20882e31d0e245412681d1023104be01980cb05c63a1c6a981e319ba07b41df80eb820e066a065c0eb019600041708d9f072a08341b840cb800203ac30f80cb025e08ec03a412f80020b844d983188197000407582e10066041c257858301f615f4097817d029e032c1e48a0a82fb000401b883881d7160c075800110ba15f451f843b0066300403a81d102631044327871515ba04c40b140eb8066000442e860705c2041c08780fb01d6033c0be86191d76) (q (ReplayFast.packedGroup 6 0xc037800101fe0cd43888131011601bc19a807f01fe000400f408b84a6204431781d11aa6247203fc10700df01bc1204017899e13d411183e50c6e1a542128e2f0a5a101400b80d280df0cb42bb806b00de025403f8a0d065a022c39e87210d9e335426784f50b46088c1cf8b43169e275a03fc06f000617ec03f808b0e7a02446e68e050e3901be04a8003020201bc264817f076202cc6df81f70ae202b2037c6230a92024c2c28095099218ac2f6845705d60ec4001809305a224042a481f90202188c109821f062a039c1f2834b077a067c1fe854903f2221c3118947012e127c23c881100de132a049c0030202025427c84c9076201ac05981050aee02b404985a3081902560018095024603fc00081cb032603340e8854901ae2042091c0950006048c093808b0e7a0cb44e582f71a222562091c123012b041c0018549020203340fc85810a92000c08080cd027203340e888870bf6099404881cf0ea21d5436285e30a720bd44b088a3012a27aa09cc57703f104c6000814881d316bc166827d1111023604c808c81cf052c57d40e589e60392052c0e7011a0e642a98735032a0a4204bc3350041023e048871d065a363a030c2e100321c4c768404d8c3a0b8430388c9136603a467783170ac215942ae8b34805716940b68138800702940f6802b009a000c0a782e5072a1c4c1804003809a00ac001854904de023c25c81290cce0f442f48b85056e326c109850b070a02e40308166811f188c10884b90252187c2c2808d0c8a1e1406680e7011e356c0d580970ac602e2026c1310ae200ac052814f03ca041c08180ff0006013405780b10e263c6410c8508809b00ac052813107fa19142d4814f01e6040c06785cf009a02e413c85b48263000c0d380af0261069e01580030a92188c2c280a507f2069c2d784f5075205b420141a7814a000c0a781d1020e03fc0c986bb10220cd42cd4193866a07ba0bec0ff05c21694163816d0222158409c408f811e0ed478741798c3e0b8417c81e513f226cc16981739b4a0c620aac4af089a0b8417c803d082620e414d83c9028336446e083e4805702940f680a505c20be401581410ae20b920a0c02b0ae205020a4c60d066a24ea0a0c0a5020e03fc001884d119e091c05ac6250e7a1b3c3c08335126102360948323007a0a4c0eb8da51b3d00ae00186230a921614015808d0c0e0b840a781f103ca05f202cc0f7047900ae015814f011900ae02c80030a92188c2c2808d03e2079401580b501ee08f40a08339051902d617086070c3a26cc4648cef01d215742fb402b811a079417086230c0e016400185490b0a043401585af09f20ec420581b9082500ae0e8810d04aa0d144be833500560d74408408d80b2000c3da405980061524311858500b23bdc1e884bd0252326c759845508a62e1410980b5011a16bc495837500c20ed41f2408d829e023205ac03d016a144202cc059029e029600182408133006c00881fc80b3000c2a486230b0a01642d7897300061524311858500b2026405281e501fe07440c983a9029233fc10a889a8293233c12382d91021029612386231202251c65c860d08860a1c312409980061524311858500b21324059862b020e04142f885f503fa096c0df82130bce157c08840598c460744052808d01fe191c461809904fe091c67f854900b2204204cc0ff0131044630e83151b4215a2046c623011a251c0b98cb8814b041c31181d10a9202341918901128e127c27488110a7e0abc080889881170cb460840418f221da43ca878b1bd61e4a001c0410116000c2bb80010c46029465986a301e203f40bc81a70292006c11e40a58002188c0528415196502960008623014a000435180fd02f2069c0a4878d065a04443cc84630f1d052625e8129012e187c45580b90ac60dc457541118f2a12943c7409784020f2476a40418116000c2bb80010082188c12785b3066209840aa8625102e1cf43908148808301ac04580030aee000408884dd03c20cdc0f586a50352025c45c87a101fa01020f5c24f00fe189439e8721065a052440d41e1822200040018123865a35144e5411180d6022c09184cf09ee1a940d487a101fa0444000832d0aee093c0018a0d0c4a1cf436789cb02aa1e9c4da412380020cb42bb824f0116000c03f86250e7a1c84183812319220e9a091c1491389044604b88b9008308f4020810b83ae324a004c1110011022e091810b00060004311808b196604462d7800101ce06ac051823f04760834105829100ee023c08840a380d6028c6208e651b7a092a045c1230216000c0008623196600262d7800101ce1ebc2a98197047e08ec148828b01163b4c0cf8008832f0004073806b014639940cb824a824700043118cb3000215dc001810b024613d412784cf11720e7c09386250e7a1c845a187a31c1a0cb44df4127865a2832020c5af03c2010419780771af9048e0008623196600042bb80030b0201fc12786250e7a1c8409181d100d6049c11f8b5703d5049e0e88001030a092c16482cb024e0bf4174830b0542318c6e941eb824e0616196841e824f226403f8253065a26ba091c4810f461efc408410b8006033411d810a822312d405c82810a160f3414d8c6b0bea0dea085c0cd0002188c08580a31965042e0008249181a073c196834c814b16cc40b817304e9) (ReplayFast.packedGroup 6 0x145c18781210691022e004808a812301ac2bf800905a215d42a4810703f2024426d8dcd01520ca415f8af30eaa14e44f740a981522bcc161895481531d540518539120d02460048107011737f44b2408781163222037c4cb11e607644ad406b80d6021c2ba86190afe01bc170800905a2152400a84bb0d1a053c0848e39023e0c5418c8365090a02a4199894912aa024447c40a990262184438809186b602443908691090214c2048c2c306b61b6c39783811aaa148428e8d06802b0b840448014811f37e46d28ed081130b840a7810901ee38e46fc406f8aea002403788010a920b440fc85fb011201fc1998329058a0d6c059870905dd0226400854905a207e4414808f065623fc483808911dd023e3fa87ed0ffe022627382c30a722bcc3aa40878c3200242a484c71b3218e404082e1029e043c0438e39038603b2040c08106660ca4413408180123764402407f86660ca4403406f80de0ccc194881e80df1fec195890480d70744004814f09b5005600a806580ca39dc61f8df880cb3c2c18b405f8c3218040e3831280b70bb4740403f83ee1012004c583001100c62fd84ed00b5007e05684350061002600080091965005e42f84e7109d002600b80010012000c2c183590f3d005e00b86b30012000c2bb80010f3e17ec17e87a90c5e0b7400f87c50d4610540cc80cb0ed9007e3e9853900021e7c2a487bd0c22133c00f87b90886024c0af818709ba3b2c3c4839f11721eca00fc61100021e7c08087c50eda111c2728092802f160c00480030aee1f4c000879f05fa1ea406b87bd0f9618bc16e87c50c22137c01f40098006000400b80090d66017a00bc01f00020204004806b0aee019400b86b3099e000c037807f09ea22e41cf80a915c1007e04080090d66039200bc6b3000601bc0448017073e06d400f4089954a01fe5708e3301e101be35981e880cb105403240098b02000c00480010b06017e1ac89f48013160c2bb8089011e020409b80010006152417d805f08d601fc35180910332154c471819704060cfc004868900de2a9405c81b501c603344f281dd1331033629c83a50742000411085fb01c603340ee81d30f3a0cec3cd88a50d9605d4325815d13b503363a887250ea61a5c44b81db02ee083c6058e470ab502e64d08e4905862bcc071406f800227c43a5806f0c5a2b2a02fc0810aee000400180e500be27945698aad088618446eb81b5012714e40d2405f800606d427385fb0ea61c14001847f157100c629c86110eaa00c40ea82f310f2112402f40898b060204000800301ea315c2bb80cd16861c9c3828093017218c41ac8089044e274207ac00315ae020404780030aee2a9408280f50216002603f80910011042e0018ae11686012439385dd0e0a117424c8ab881eb00040408003154a041407a80f113d903d636380010bf603c472480f4820b000c55e40fd8e06176c2ee874d0a9d03d62ef816281e314e42fd854b0d6e1c9c2ee8c4c811f02042c1808f00060212072c003154902b62fd87530eaa0ffc38d82f306fe148c2f2846d0cbd023e00185830aee000404780ad019a2d0c390872f06b20df44f28733137503361ac89ec81730d644e440ad86b227c2047c583010215dc0018b6f011e02a60da8048811f000c570408993ca2f4c4e4408594ea0e8c55240818b020204042810501520392042c081010a131422b807f017102160018081020a0404359800112c615dc03580e50416021404481b5011d0216040810501ca082c01180f5019a1314144808505aa3bd432c408f800202b412540818b02023c04040cd80fe3a641e48024811f132403585a506d2023c1d5834707c9023e07a8105064a0cbc085408181020404000888700061324035862b0b020ec418d8583020a15dc0da8d97011e02b60e880e2811f113c0c8820b0496081c05680848103160c2c08003020200044438d6f0aee3aec04085fb0ea61c6c327865701c6023c03f8e9907920c92047c355019a023a071c5fb0c9e1c54240806f13d903360ee89f4810335bc06688ed15ae27d44d38a7503a2068404040cd91da27d44d3832714e9007e2fd801f0d6e2682047c99912fe13a442389a31e0a148a00fc5fb1a861adc4f640038a92000c00f8011003603340fd814f019a023c3da40cd811e007c31180010eb9023e00f80110036000c2a4808f03f6053c137408f8a92000c00f8011003600040ff8019011e038c70180cd09363b1c20a8116819b378c2a48011003607fc03b807b0d4a033436a887b099e09a2071c6a5019a0c6c35280cd017301ac2bb83b1002d023e000801f0f6e023c70184a5003e00043db808f1c06139c05c8ec701af04a430f80b1015e01ec03c866d0a222bac18240b98c1a247a047c01f0f6e15240018011003607fc07080cd011e1cf406b849f0171035e312860d01730c6c763408f8006221c2fd808e81672064273881e81470774037c5fb19f5007e00f81ed00dd027667780e31bf101be68a801f803e000c2a4806f012f29f404ac0011ab101be120801f00de025404b8065825212e403280a3041a02e428583cd0c99025e04a8003003e01bc443832d030a272c04b84a513cd025e04e8cd4812b007c049c07f012304a430f84bd01e203f401282a90792124203fc2eb053d01be0e6821a803f01bc03f8193003d022e2d88124803f)))) (q (q (ReplayFast.packedGroup 6 0x643038049029e07c40f28011055200cc1fc839514fa0b946698dba8023005c2b88010802f0064024814f000e0b84001801701fe041c00e88e303a2007a00bc0190092053c0f281d100220b8400380090006152403285eb0042255c020801704ae0c2c08c85c902f60d0200bc01715aa006c1998182808300640a782e103e207441fb830b0006001c0048957002e007e56a812d003d00860048019029e001c001810d036a0084020833306ba1fa2020c35d110500864ab802103a20102024c0110ae2001c00c803301fe000c0048037020e152428b81d100920c3c0df80ee809304f44718ad50eaa14e457040418eaa14e4199886a80371d542f085390035005e19980168067001c00480030057255c199887280430ccc0b840118032001c303800900061524008802b004204340a7803d00660104170860701ee053c01e861f0dd2114c068404183a2152471c81fb038606743238ca11d5216c45bf85a1010900ce4a9833310dd00ae094809707f2053c229866705c900860088019001200840a781e500560554026402b829e07940aa81788043004400c82e1000e00242a48ca1006e170c50288c88023006417080070012152400880ff00421ba42c280330ac200aa010c0ff011218742c24011800e006432382e10c0e000c020814f03ca008430e804901e6041c0088915042a0a5413f827d1e06101427f4011954e0d542fd801111d90126010801900820b840048033029e079402685610056104a020c0190c0e00242a480370a2e170c010861d0082041c05940418c3a00242a485c300320b846fc803d1c7100de0a780188067187404e40218012001c650401f8bf61d543a885e10a721c2c54e815b08bd006e4858dff15390066003800913550046525811b1599002e1f380c0800f002430c8007003602bc008800b05c20064320856f1b3208640a683188033002c00880070c3200242a4881505c202bc03d86190c6e2cac09780950629002e2bf8019000e004400585490012026435986190256007c6cc863700de15d4043808a803f134c0084019800e004400f800900321de200fc6b3016202bc25f851105fa39f200cc00700120044359877b00161ddc24c857f0a9200240038099002202bc053807700f60b5c3b984d304d1002e2a48009000e026400886b3015e029c2fd800b0c823b3410d82fd01c20b5c1a98787003202443a9870f0652010200cc54901321dd43b980210145004600380af003218640048549003e0b841df8011096e04d401b401180660064008801b029e07ec08980a700fa01dc03d8079036609c40dd8eb70d9217242cc40338c3200cc32184c2806702c401981c90a2218e438683d71b5900ce30c8060803f18643b380070022006408a801f000e02c400485490066016462885110091016600480070066007c2a480a7016202bc00d86190c022c9c28680490ade0864115805f170a358c1b84049813202bc053807d00ee01ec095880105ae01fc36b86bd0582106c26b8c98803f001c004877506561d6a003c6190ece001a00ac2e1002a01940f2814e800f01ac0248007029e079401e801f119e0164526406b803e0124003814f007a07940c8810d15f229aa024c06b00120122019c06d006501ae00f84e7010201ac00f84e7001224c2040c009003e02040468101003e02461948d8e811b13ac26f810110fd01b61948333103900ce3fc832b1205007e00386190c020024019801f05c203fc1fc8107029e134c3a080a10aea053c1fc802305ce013c78683e480cf1264498404f85c205cc0b2401f8012007c024ca5d13cd007e30c803309a6366431c86370aea15fc003801f00da012419489ee809301b422c80090a92024c02480a5011a08140278c41137a149c04889b0809327cc162800913a6110c24c861118fa26f403380490a4e303417489d304a20c2c0278da502b2373c4ee847b0631019e31689dc809314e400485fb00921d542f2839f03a2089411982db040a2cb420183150632329c03383eb0865024e194806d8012254422c80090a9224341ac806d127602940468205009e3104492891d012318bc018406d888618441228092803f15d400f832913de001c019801f065215fc004806b13e60b140368101181901b630c857f09a636642ba828f0c7218dc048806d136102464f985390bf618bc07c875507fe0e7c0e88435040a26f40738222803f002448680330aea002400f828f1261007e2ba800912a20024019893b000e24c42bf80090f061dfc4aa801f00da247200fc3590c2214e4317801f01f101b630c84d31b3218dc2ba857f04be360c1b482b480d70ca44e540338012020400380330c32053c0f281f105c218042ba806509760aa40bc829b0dd2121c200896b1b2201b41f24033800e186404082e10066008c26383ab1b3218e4416400780d6024400380ff020e233a037c329069d001e035857f09a602440458009000e15240fc82d101520afc1948c9700de279a054c0a90586325c03789488153251426f893e80df147c64a40078a92001c26f806e8123186403584d31b3218dc2ba857f0c0200242a48091015a02a404340b39afe0d22043c2d10a9207e426d8dcd010e2aac57940878d221cbc2fd864f0eaa14e40598329010e27aa059c087129d02b6048861900d600243008549011602a604b80f3029e) (q (ReplayFast.packedGroup 6 0xdc6bd8eb501b200d46e080ff007232bc6338bd7044a062464f86851bea0f6c1f08e2b19962e1c6878d0b1a420a7403980bf054900e606c8335000a39d41bc8575189e3b841ed8e2b18ea155c6434037866600a400f8005006e0de472e80f30072393c07f816b06f200e406d8041044a08b45948b1d1bea38ac01d8b0c80830de401c80db063e0ccc65f8b2d18262efc064804300e2063c6e386811c560a9c660403b831e01c418f8333054608b45a48b17168e105c06f80c3080d00e6627822d164500de657822d166d00ce00f816f1cea1aaa014c01f1776354c01e802904f23b042bc82d08053007c002802919d6329c17f891b003e0014016c03f0ca500a600f800506ee396c6578e4f0452136448d401f80520dbc6258e4b1aa6004c00f80f301fe041c01e81d10e2638740ef85750afe0dbc6c98299019e062c131831f12de28b450788b314020b042fe8b011ab9007e625836f005203cc07f81071aa600f40e887131c3a22142cd893112ae007c0158024803f13bc15982bb1d22033c2f3894d003e2492015c57b023100a6725836f1896354c009803d05c600146e080151b722c3c329880480270b3c0094005805600142ba821c800b00ac0208005038a00b462582f1177639c464f8e07006623c41908e5b005235ec59b40338fbe257a016c033005707140168e9b17160ae47618005038a23ec0158bbb1ce200b411b8ceb1716332c024826b170e00ec0cd402d800a071447d802b177639c401181371b6a012c0168b37006e00a60148ccb036e33ac703803900a900b647d8023005600dc01640498dfa23da016c1511cb5001601688fb000a08dc01bceb91be500160e2802d11f600ac5dd80051716012c1178048800b071401688fb00562eec01b8049045e012c2b88004809723ec64f81e31ce900160e2802d11f600ac5dd8e9b000a0ae459b8e75122e3b0c1608edc8093071447d802b177633ac1048e74806f071401688fb00562eec11a8ceb066a39d2016c041005a00da020cb91055618542b780d51b320b4431b86a6806f00dc2ba821d007f35ec72d4037966608bc0198b28805b08d4119802d192e00ce2ba8b8a805b15d45c8402b86de36a46a9402585c60172009c2e30025008601081370047000c48c4021826e1d5c09d8003026e036401180210619008e09b8003027605146dc8bd6804312ec099401f874603f200ec0030411006e0df81ff00022dea00bc473179e11c45e34015817610fa009c05d055a2eea004c6430319001e2fd85fd1259000e00380090002000c00a80170ada004a00bc575002b001c05880090e26000405780a716423bd43a240138efa0cd43e64007800e15b4009800905c2181c0038853002a002400d80078012001c0098037000200f40f380250471001e0098009002e001c0048001000615fc016400780260024003801785ce008c00ac3f9012d001e0018009000200b4009861f0f2e053c01e84b705c2181c31480151092005c01083150226001c37481e508a60f2420081410535001e31b861f00022dec0fd811f03861104425836b0bfa001c382845f15a2129c4344007800e19c43a94017829e00f4000866f037a02dc15485110535005630f80010c0e11340e081548027004c2b680090002000c00b80148037000c00085750059005e2ba8013802e002400980ff03d9005e0048001002603fc0a782e101ee023c30c802a8027002400b8013003621340c98001039602d200dc0090026041c0f64013802615e40048013008200cc00b803719ba07d40f380eb008200040e881b51802067409e8aa5134e17f400e8273049a3c0435c4017801200dc00981e700820ecc00b81ed061e15e41f68b6500ae00fa00bc0490026002401b81f503ce07440198041000206d400b80f30f5615e447182d1027a06744d380510a1e0d5467f8b03003d005e1d98041036a16ac000857905a204f40ce80170036012c5278d75084a38041f28497028e2892025c4d50942238c0d78ad70136068c62d4049802616ac004803703ea079c01982e10002041c02584f900ca15e43238284808307cc0a740338af6004e0048001002600ca01bc14f001100ce0018015929a0cd456e40138afe002400a861905c20004303801307f2053c027814d1e1a01a2009c0150c320b8400084d31b3218dc0a78095020607ec5bd83150386004c15d82b4802b00040018015005b06b44a5833310cd005617080010c32005407d808f029d009630185f10a7a187c0eb856b0049008630f805a803b268c4758d5d14e50026004801d1355007e1268272803b15f400e80031c3500762be800900062b7200cc03b01a5004657f8afc801315ec2c18003195627a2003c62d1589000e0048003000e1f5a004c019002200cc004814f06020b92004c019002200cc00e8009003e0fe42a0861d05c2181c050817c803f03fc08383f9029e1874170860709ea007c48a874102da09f4016401f8a82133c1e583a9022200141f24009803a00cc00c8009006e152428b86070c3a0b8429f85f7020e35fa00ec019006600440038003006e008408383f903a203fc17080e9003a2b54096801e804300dc00c80330022001c3038009020615245bd85c30a2e32842cf83d306123bfc009401f9802361c3aa85390105005e40180171105006e199884e802f24e40b0892e8023) (ReplayFast.packedGroup 5 0x740018051096e0004017813306de392c33b84cd002a00ea01bc01d099a0b8c0018643013e14d200ac2e3002900be001801d096e000401b8133099a0004002813f1af600ba028c01d0c8613344af404f800223e2026c00112760004281894880971244548843e808f3ad46dc8e4f182d01062c1801c80772c3c01b403385c633f2016c01d008e12c40018617020e00ec1eb8032803b002400e8001005900160008004801b000400640358082098a00ec01d12ad00c601a8935124200c44934043808618fa024c00912262012023c583005101160048e7080871804303802c808301ec03e8310806f00244024035806e000401a89ce806f002449b403580060c74509402380460b0c16288f8804f06bc5874021820624240f282428027364c289400d86de392c0094009863e002419a802080130024001857f14590026001857b144e00dc0018043001a20cc2ba8a2b020e283c2fe8047004e280401a8d9d12de1cbc3988009067a381460440378006010c00688330aea28ac0838a0f008e009c50085b116ca15ec51385390086000c3d28041008a138403a896f173e0c3a013c003006e010c2bd83f3020e15d401380490006283c5158a27074603c2024c0430006011a013c00309ba381431a81a9004d011e1ae80ff1165010e19480031359010618f8003065201044d4403f808200fc4ee4041800600044a0831f143100fe0018a80803709fc00d403b889a263a01cc435124100de0068832806b2e4c5728de4806736b431c8796805b000c5e440298006312a013c4d11a35008e37389548043000c517401f80060ccc487400d80060cac19989ad0002246a002c029003e00140168e71195e008459b80271c9e00dc09f8ceb00460032013c029005a39c400f8021166e00146338143001a03fc3f88db909b10086014802d1ce2007c0028d7b1d6a319c26c80210fe203fc006c01f000a00a40168e71195e003459b8d7b1d6a00d426c8bd710ee05a461586ab0e9e09ec665400d803e0014014802d1ce232bc0068ceb006e396a006c029005a39c400f8005057a009c0cc8e4f001a13645eb8c2b115221dc3f88dc70702041c6c586db121e198434984ef017a05da013c053003e0014014802d1ce232bc1788c670072009c01986231cb205bc0ab80470d55009e5c382d102d2099c3558026806700b40148e71003e0bc40028caf18ce00e45c380bd0cc21b3401984d9067500ce023803307b2122201ccdf51b4e327c1338663018900de06382971c9e00345eb8701185500d600f803e804703fc0c08023006a0b444c98ca50c860a0c4af40358b9a10c2016c01f000a00b4014801f000a))) (q (ReplayFast.packedGroup 4 0xa640d8815707b600040048e050316033c01a8711009e0b0c00b8011007224ca005c489003a002c2ba80628017002c0008009003620140038022801700ac010800b175a0004004801b100a041c0a9800500ce24ea015c0010012001c4a4402381fe252400081a11109008600080091236001c0058009060600fc287804d1961006e004800100330c8448d400f80560072005c0030002011400e857b06ca04645dd4007803a190c0288003000e0d94266857b1b3217bc0058bbb007a006c04f8f02801700040018045000f00fc00e802f00660f841ed857b0afe389407f86150bd617b4268810700a2074425b80010c5a002400380570032008c0a88437001e00dc4b985010a0e0084018839d088e002a011c00100ae001c31687110c9e013c3588885124a008c13b4019803a190c0c68e2f00321f82019c01d006600bc2bd8e2501fe185408380510c8600240298043007e000402b80548087007407f80010a0e1c44488804280af1384272887c80ab18b400081d1129a04744a84053803a0024017857b1c4a134400184b7182e00742f7803f0c5a13740008107000e03fc0018199013e141c3198699110a1c6448e4033803a000c1b7802f00a215ec01e864300a6010c00d80ff01e600ca029c01d00060dbc71285ef013d00ee0cf8032805f) (q (ReplayFast.packedGroup 3 0x7400280090002002c00d8805001a085c003802d1c0a15ec2ba80ff12362474498894d12a20b6430982df10f2116c07c4005803a0024000800b0036201425f8004801b0074005802d0012001c00084bb000a003407f88050092129c190801e801b007400584bb05c600240038001001a003c40280dd004d003e00880ab001e0092008c011001e2eea008c0f31b2600ea006c01d09760b8c30b8eb507b6012a005c00b003a002400084d300322012005c00b06de354c72580090002011c0068805002a19dc587400d803a0024000800b0afe2554003836f000a011c6a9803d001a004c6c98e4b0e26041c2ba80ff01e6) (ReplayFast.packedGroup 0 0x2080290006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22467 : (runProg 6 (evenMask 217) (s22467,get4 s22467 0) p22467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h74 h79 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22467 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z916,(R (R Z5463 u63 63) u127 127),Z916,Z916⟩,⟨Z1969,Z7301,Z1969,Z1969⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z267,Z4914,Z267,Z267⟩,⟨Z1114,(R Z5761 u109 109),Z1114,Z1114⟩,⟨Z2224,(R Z7479 u104 104),Z2224,Z2224⟩,Z3425⟩,⟨⟨(R u74 Z479 74),Z5079,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u28 Z1347 28),Z6519,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2401,Z7722,Z2401,Z2401⟩,Z3708⟩,⟨⟨(R u74 Z691 74),Z5268,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6987 u104 104),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u116 (R u100 Z2711 100) 116),(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R (R Z5493 u63 63) u127 127),Z970,Z970⟩,⟨(R u7 Z1996 7),Z7346,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z315 7),Z4945,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5786,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2249,Z7572,Z2249,Z2249⟩,Z3472⟩,⟨⟨Z514,Z5139,Z514,Z514⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6787,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2472,Z7793,Z2472,Z2472⟩,Z3776⟩,⟨⟨(R u32 Z774 32),Z5305,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1720,Z7179,Z1720,Z1720⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4858 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1006 116),Z5570,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2083,Z7385,Z2083,Z2083⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4978 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1195,(R Z5825 u109 109),Z1195,Z1195⟩,⟨(R u100 Z2279 100),Z7629,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3531⟩,⟨⟨(R u28 Z556 28),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1455,Z6870,Z1455,Z1455⟩,⟨(R u121 Z2547 121),Z7831,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩,⟨⟨(R u65 Z845 65),(R Z5374 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u36 36),Z7232,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2888,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4888 u63 63) u127 127),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u117 Z1064 117),(R Z5727 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2161 u10 10),Z7454,(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3355⟩,⟨⟨(R u1 Z405 1),Z5037,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),(R (R Z5868 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 Z2354 62),Z7675,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3632⟩,⟨⟨Z620,Z5203,Z620,Z620⟩,⟨(R u62 Z1519 62),Z6931,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u116 Z2646 116),Z4044⟩,⟨⟨Z891,Z5398,Z891,Z891⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z7267 u104 104),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u57 Z2945 57),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4773,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z5467,Z942,Z942⟩,⟨(R Z1974 u104 104),Z7308,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3018⟩,⟨⟨Z271,Z4923,Z271,Z271⟩,⟨(R Z1123 u94 94),(R Z5766 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2233,Z7495,Z2233,Z2233⟩,Z3441⟩,⟨⟨(R u74 Z483 74),Z5085,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1378,Z6725,Z1378,Z1378⟩,⟨(R Z2426 u63 63),Z7729,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3719⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z7006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2749 117),Z4248⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4803,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z975 28),Z5501,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2019 71),Z7364,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 Z3114 116)⟩,⟨⟨(R u71 Z319 71),Z4952,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2258,Z7598,Z2258,Z2258⟩,Z3498⟩,⟨⟨Z529,(R Z5149 u109 109),Z529,Z529⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6802,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2493,(R Z7808 u104 104),Z2493,Z2493⟩,Z3787⟩,⟨⟨Z797,(R Z5319 u109 109),Z797,Z797⟩,⟨(R u100 Z1739 100),Z7187,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 Z2813 126),Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 Z1015 116),(R (R Z5580 u63 63) u127 127),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u57 Z2097 57),Z7394,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3317⟩,⟨⟨(R u7 Z341 7),Z5009,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1209,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1209,Z1209⟩,⟨(R u100 Z2283 100),Z7654,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3570⟩,⟨⟨(R u74 Z573 74),(R (R Z5177 u63 63) u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1487,Z6880,Z1487,Z1487⟩,⟨Z2560,Z7839,Z2560,Z2560⟩,Z3868⟩,⟨⟨(R u65 Z853 65),Z5380,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1793 100),Z7242,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u116 Z2911 116),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4893 u63 63) u127 127),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1077,Z5736,Z1077,Z1077⟩,⟨Z2183,Z7458,Z2183,Z2183⟩,Z3373⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5050 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1274 121),Z6041,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2362 62),(R Z7700 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3645⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5212,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R Z1579 u63 63),Z6942,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2665,Z4060⟩,⟨⟨Z901,(R (R Z5407 u63 63) u127 127),Z901,Z901⟩,⟨(R Z1894 u53 53),Z7274,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2952 121),Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,Z5474,Z954,Z954⟩,⟨(R u7 Z1981 7),Z7326,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z293,(R Z4929 u109 109),Z293,Z293⟩,⟨(R Z1128 u94 94),Z5771,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2239,Z7513,Z2239,Z2239⟩,Z3451⟩,⟨⟨(R u74 Z487 74),Z5093,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1386,Z6755,Z1386,Z1386⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z7782 u104 104),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3754⟩,⟨⟨(R u7 Z720 7),Z5283,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z7022 u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2761 117),Z4280⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z5534 u109 109),Z982,Z982⟩,⟨Z2032,(R Z7372 u104 104),Z2032,Z2032⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z326 71),Z4964,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5806 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2271,Z7602,Z2271,Z2271⟩,Z3505⟩,⟨⟨Z543,(R (R Z5156 u63 63) u127 127),Z543,Z543⟩,⟨(R u28 Z1410 28),Z6833,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2504 u104 104),(R Z7818 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3828⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5339 u63 63) u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u100 Z1749 100),Z7196,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2825,Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4867 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),Z5711,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2119 121),Z7428,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326⟩,⟨⟨(R u71 Z361 71),Z5014,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1230 u96 96),(R (R Z5842 u63 63) u127 127),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2287,Z7660,Z2287,Z2287⟩,Z3596⟩,⟨⟨(R u74 Z583 74),(R (R Z5186 u63 63) u127 127),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6910,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R (R Z2586 u52 52) u54 54),Z3876⟩,⟨⟨Z864,Z5388,Z864,Z864⟩,⟨(R u100 Z1799 100),Z7258,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u57 Z2933 57),(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4902 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5746 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2194,Z7468,Z2194,Z2194⟩,Z3382⟩,⟨⟨(R u74 Z467 74),Z5058,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1288,Z6315,Z1288,Z1288⟩,⟨(R u62 Z2368 62),Z7712,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3663⟩,⟨⟨Z654,Z5224,Z654,Z654⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6955,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R u116 (R u100 Z2698 100) 116),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z907,Z5415,Z907,Z907⟩,⟨(R Z1919 u109 109),(R Z7284 u104 104),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2961 121),Z4753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4789,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,(R (R (R Z5487 u63 63) u109 109) u127 127),Z966,Z966⟩,⟨(R u7 Z1990 7),(R Z7338 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z298,Z4938,Z298,Z298⟩,⟨(R u7 Z1137 7),Z5777,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2243,Z7519,Z2243,Z2243⟩,Z3458⟩,⟨⟨(R u74 Z492 74),Z5100,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1391 u92 92),Z6761,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2459,(R Z7787 u104 104),Z2459,Z2459⟩,Z3760⟩,⟨⟨Z758,Z5296,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z7027 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u117 Z2769 117) u125 125),Z4296⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4849,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z999,Z5546,Z999,Z999⟩,⟨(R Z2052 u36 36),Z7380,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4970,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1174 71),(R (R Z5816 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2275,Z7619,Z2275,Z2275⟩,Z3521⟩,⟨⟨Z551,Z5163,Z551,Z551⟩,⟨(R u28 Z1414 28),Z6857,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u57 Z2509 57),(R Z7824 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩,⟨⟨(R u1 Z823 1),Z5366,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1754 100),Z7201,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u117 Z2863 117),Z4584⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4875 u63 63) u127 127),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u117 Z1053 117),Z5723,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2136,(R Z7439 u104 104),Z2136,Z2136⟩,Z3341⟩,⟨⟨(R u71 Z366 71),(R (R Z5020 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1234 u96 96),Z5855,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2316,Z7669,Z2316,Z2316⟩,Z3614⟩,⟨⟨Z599,Z5197,Z599,Z599⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6920,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R Z2635 u52 52),Z3881⟩,⟨⟨Z877,(R Z5394 u109 109),Z877,Z877⟩,⟨(R u100 Z1853 100),Z7262,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2941 57),Z4733⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4907,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5756,Z1103,Z1103⟩,⟨Z2210,(R Z7474 u104 104),Z2210,Z2210⟩,Z3388⟩,⟨⟨(R u74 Z473 74),(R (R Z5072 u63 63) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6427,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2391 126),Z7717,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3691⟩,⟨⟨(R u74 Z679 74),Z5233,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6978,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u116 (R u100 Z2704 100) 116),Z4156⟩,⟨⟨Z912,Z5454,Z912,Z912⟩,⟨Z1931,Z7291,Z1931,Z1931⟩,(R u62 (R u57 Z2966 57) 62),(R Z4760 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4766,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5464,Z917,Z917⟩,⟨(R Z1971 u104 104),(R Z7302 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z268,Z4919,Z268,Z268⟩,⟨Z1115,(R Z5762 u109 109),Z1115,Z1115⟩,⟨Z2225,(R Z7480 u104 104),Z2225,Z2225⟩,Z3427⟩,⟨⟨(R u74 Z480 74),(R Z5080 u109 109),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u28 Z1349 28),Z6521,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2402,(R Z7723 u104 104),Z2402,Z2402⟩,Z3710⟩,⟨⟨(R u74 Z696 74),(R Z5269 u109 109),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1659,Z6988,Z1659,Z1659⟩,(R u116 (R u100 Z2712 100) 116),(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4796,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,Z5494,Z971,Z971⟩,⟨(R u7 Z1997 7),Z7347,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3071⟩,⟨⟨(R u7 Z316 7),Z4947,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,Z7579,Z2252,Z2252⟩,Z3489⟩,⟨⟨Z515,Z5146,Z515,Z515⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6789,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2478 u64 64),(R Z7798 u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3778⟩,⟨⟨(R u32 Z777 32),Z5310,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1729,Z7182,Z1729,Z1729⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1008,(R (R Z5571 u63 63) u127 127),Z1008,Z1008⟩,⟨(R u57 Z2086 57),(R Z7388 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z338 7),Z5002,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1197 32),(R Z5826 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2280,Z7636,Z2280,Z2280⟩,Z3545⟩,⟨⟨(R u28 Z563 28),Z5172,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1461,Z6871,Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R Z7833 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩,⟨⟨(R u65 Z847 65),Z5375,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u36 36),Z7239,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4889,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u117 Z1067 117),(R Z5729 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2162 u10 10),Z7455,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3357⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5040,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1268 121),(R (R Z5872 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 Z2356 62),Z7677,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3635⟩,⟨⟨Z621,Z5206,Z621,Z621⟩,⟨(R u62 Z1520 62),Z6938,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u116 Z2648 116),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z892,Z5400,Z892,Z892⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7271,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u57 Z2946 57),Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4774,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z945,Z5468,Z945,Z945⟩,⟨Z1975,Z7309,Z1975,Z1975⟩,(R u57 Z3020 57)⟩,⟨⟨Z289,Z4926,Z289,Z289⟩,⟨(R Z1124 u94 94),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2236,Z7497,Z2236,Z2236⟩,Z3443⟩,⟨⟨(R u74 Z484 74),Z5086,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1379,(R Z6726 u104 104),Z1379,Z1379⟩,⟨Z2432,Z7772,Z2432,Z2432⟩,Z3733⟩,⟨⟨(R u7 Z713 7),(R (R Z5276 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z7016,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2752 117),Z4260⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4804,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R (R Z5502 u63 63) u127 127),Z976,Z976⟩,⟨(R u71 Z2021 71),Z7366,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u71 Z321 71),Z4955,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5799,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,Z7599,Z2261,Z2261⟩,Z3500⟩,⟨⟨Z535,Z5150,Z535,Z535⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6812,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2499,(R Z7811 u104 104),Z2499,Z2499⟩,Z3823⟩,⟨⟨Z802,Z5325,Z802,Z802⟩,⟨(R u100 Z1740 100),Z7191,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u126 Z2815 126),(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1017 u92 92),(R (R Z5586 u63 63) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2099 57),Z7405,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3319⟩,⟨⟨(R u7 Z342 7),Z5010,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1220,(R Z5835 u109 109),Z1220,Z1220⟩,⟨Z2284,Z7656,Z2284,Z2284⟩,Z3582⟩,⟨⟨(R u74 Z574 74),Z5181,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6902,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7843 u104 104),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3873⟩,⟨⟨(R u65 Z854 65),(R (R Z5381 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1794 100),(R Z7243 u104 104),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2913,Z4668⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4896,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1079,(R (R Z5737 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2189,Z7462,Z2189,Z2189⟩,Z3375⟩,⟨⟨(R u65 Z424 65),Z5054,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z6043,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2364 62),Z7701,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3647⟩,⟨⟨(R Z650 u109 109),Z5216,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1590,Z6945,Z1590,Z1590⟩,(R u116 Z2694 116),Z4104⟩,⟨⟨Z902,Z5409,Z902,Z902⟩,⟨(R u117 Z1900 117),Z7277,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2955 121),(R (R Z4750 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4783 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z5476,Z958,Z958⟩,⟨(R u7 Z1984 7),Z7328,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z294,Z4931,Z294,Z294⟩,⟨Z1129,Z5772,Z1129,Z1129⟩,⟨Z2240,Z7516,Z2240,Z2240⟩,Z3452⟩,⟨⟨(R u74 Z488 74),Z5095,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1388 u92 92),Z6757,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7783,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R (R Z5284 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z7023,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2764 117),(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4812 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z984 28),Z5540,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2033,Z7376,Z2033,Z2033⟩,(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩,⟨⟨(R u71 Z328 71),(R (R Z4965 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z5809,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2272,Z7606,Z2272,Z2272⟩,Z3506⟩,⟨⟨(R Z544 u79 79),Z5158,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6835,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R Z2505 u104 104),Z7820,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3829⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5363,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u100 Z1750 100),(R Z7197 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2850 u63 63),Z4548⟩⟩,⟨⟨⟨Z141,Z4869,Z141,Z141⟩,⟨(R Z1047 u53 53),Z5712,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u121 Z2123 121),Z7436,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3328⟩,⟨⟨(R u71 Z362 71),Z5016,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1231,Z5845,Z1231,Z1231⟩,⟨(R u100 Z2288 100),Z7661,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3608⟩,⟨⟨(R u74 Z585 74),Z5190,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u62 Z1507 62),Z6911,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2611,Z3877⟩,⟨⟨Z871,(R (R Z5389 u63 63) u127 127),Z871,Z871⟩,⟨Z1805,Z7259,Z1805,Z1805⟩,(R u57 Z2938 57),Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4903 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u54 54),Z5750,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2196,(R Z7469 u104 104),Z2196,Z2196⟩,Z3384⟩,⟨⟨(R u74 Z469 74),(R Z5065 u109 109),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u28 Z1290 28),Z6359,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2386 126),(R Z7713 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3672⟩,⟨⟨Z661,Z5225,Z661,Z661⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6965,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u116 Z2699 116),Z4124⟩,⟨⟨Z908,(R (R Z5416 u63 63) u127 127),Z908,Z908⟩,⟨Z1924,(R Z7286 u104 104),Z1924,Z1924⟩,(R u121 Z2962 121),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4790,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z5488,Z967,Z967⟩,⟨(R u7 Z1992 7),Z7339,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z302 7),Z4941,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z7533,Z2245,Z2245⟩,Z3469⟩,⟨⟨Z493,(R (R Z5101 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1392 u92 92),Z6773,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2461,(R Z7788 u104 104),Z2461,Z2461⟩,Z3762⟩,⟨⟨(R u32 Z770 32),(R (R Z5297 u63 63) u127 127),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1704 65),(R Z7030 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u117 Z2770 117) u125 125),Z4305⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4852,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1000 116),(R (R Z5550 u63 63) u127 127),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z2053 u36 36),Z7382,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3205 126)⟩,⟨⟨Z334,(R Z4971 u109 109),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z5817 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2276 100),Z7620,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3522⟩,⟨⟨(R u28 Z552 28),(R (R Z5164 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1418 28),(R Z6858 u104 104),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7826 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3858⟩,⟨⟨(R u1 Z830 1),Z5371,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1763,Z7209,Z1763,Z1763⟩,(R u117 Z2864 117),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4882 u63 63) u109 109) u127 127),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1054,(R (R Z5724 u63 63) u127 127),Z1054,Z1054⟩,⟨Z2138,Z7440,Z2138,Z2138⟩,Z3351⟩,⟨⟨(R u71 Z368 71),(R Z5033 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z5860,Z1235,Z1235⟩,⟨Z2318,Z7672,Z2318,Z2318⟩,Z3615⟩,⟨⟨Z600,(R Z5200 u109 109),Z600,Z600⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6925,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R Z2637 u52 52),Z3980⟩,⟨⟨Z879,(R Z5395 u109 109),Z879,Z879⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7264,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u57 Z2942 57),Z4734⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4910,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5758,Z1105,Z1105⟩,⟨Z2212,Z7475,Z2212,Z2212⟩,Z3390⟩,⟨⟨(R u74 Z476 74),Z5073,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1341,Z6469,Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R Z7718 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3692⟩,⟨⟨(R u74 Z683 74),(R (R Z5234 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u32 Z1614 32),Z6983,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u116 (R u100 Z2706 100) 116),Z4164⟩,⟨⟨Z913,(R Z5456 u109 109),Z913,Z913⟩,⟨Z1935,Z7296,Z1935,Z1935⟩,(R u62 (R u57 Z2970 57) 62),Z4761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4767 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R Z5465 u109 109),Z938,Z938⟩,⟨(R Z1972 u104 104),Z7304,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z269,(R (R Z4920 u63 63) u127 127),Z269,Z269⟩,⟨Z1118,(R Z5763 u109 109),Z1118,Z1118⟩,⟨Z2228,(R Z7482 u104 104),Z2228,Z2228⟩,Z3428⟩,⟨⟨(R u74 Z481 74),Z5081,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u28 Z1351 28),Z6578,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2403,(R Z7726 u104 104),Z2403,Z2403⟩,Z3713⟩,⟨⟨(R Z702 u94 94),Z5271,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z7003,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2714 116),Z4192⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z972 28),Z5497,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2016 71),(R Z7348 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4950,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z7582,Z2254,Z2254⟩,Z3491⟩,⟨⟨Z518,(R (R Z5147 u63 63) u127 127),Z518,Z518⟩,⟨(R u28 Z1403 28),Z6790,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2480 u64 64),Z7802,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3780⟩,⟨⟨Z780,(R (R Z5311 u63 63) u127 127),Z780,Z780⟩,⟨Z1732,(R Z7183 u104 104),Z1732,Z1732⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4860 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1009 116),(R (R Z5576 u63 63) u127 127),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u57 Z2089 57),(R Z7391 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z339 7),Z5005,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1200 32),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2281,Z7637,Z2281,Z2281⟩,Z3566⟩,⟨⟨(R u28 Z565 28),Z5175,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1469,Z6873,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7834 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3863⟩,⟨⟨(R u65 Z849 65),Z5377,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u36 36),Z7240,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4644 u109 109)⟩⟩,⟨⟨⟨Z184,Z4891,Z184,Z184⟩,⟨Z1070,(R Z5730 u109 109),Z1070,Z1070⟩,⟨(R u74 Z2166 74),(R Z7456 u104 104),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3359⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5041 u63 63) u127 127),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1270 121),Z6005,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 Z2358 62),(R Z7678 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3642⟩,⟨⟨Z623,(R (R Z5207 u63 63) u127 127),Z623,Z623⟩,⟨Z1553,Z6940,Z1553,Z1553⟩,(R u116 Z2649 116),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z895,Z5401,Z895,Z895⟩,⟨(R (R u100 Z1866 100) u104 104),Z7272,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u57 Z2948 57),(R Z4743 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z948,Z5471,Z948,Z948⟩,⟨(R Z1976 u104 104),Z7314,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3021 57)⟩,⟨⟨Z290,Z4927,Z290,Z290⟩,⟨(R Z1126 u94 94),Z5768,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2237,Z7506,Z2237,Z2237⟩,Z3445⟩,⟨⟨(R u74 Z485 74),(R (R Z5087 u63 63) u127 127),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1381,Z6727,Z1381,Z1381⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z7777 u104 104),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R Z5277 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z7017 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2757 117),Z4272⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4806,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z978 28),(R (R Z5507 u63 63) u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2022 71),Z7367,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z322 71),Z4956,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z5800,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2269,(R Z7600 u104 104),Z2269,Z2269⟩,Z3501⟩,⟨⟨(R Z540 u79 79),Z5151,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6814,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R Z2501 u104 104),Z7812,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3824⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5326 u63 63) u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u100 Z1741 100),Z7193,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z2816 126),Z4516⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4865,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5709 u109 109),Z1023,Z1023⟩,⟨(R u121 Z2112 121),Z7417,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3322⟩,⟨⟨(R u7 Z343 7),(R (R Z5011 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1221,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1221,Z1221⟩,⟨(R u100 Z2285 100),Z7657,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3585⟩,⟨⟨(R u74 Z576 74),(R (R Z5182 u63 63) u127 127),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6906,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7845 u104 104),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3874⟩,⟨⟨(R u65 Z856 65),Z5383,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1796 100),Z7244,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u116 Z2917 116),Z4688⟩⟩,⟨⟨⟨Z188,(R (R Z4897 u63 63) u127 127),Z188,Z188⟩,⟨Z1082,(R (R Z5742 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2190,(R Z7463 u104 104),Z2190,Z2190⟩,Z3378⟩,⟨⟨(R u65 Z428 65),(R (R Z5056 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),Z6047,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2365 62),Z7702,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3649⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5220,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6950,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u116 (R u100 Z2695 100) 116),Z4116⟩,⟨⟨Z904,Z5410,Z904,Z904⟩,⟨(R u117 Z1903 117),(R Z7278 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2956 121),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4785,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z5479,Z961,Z961⟩,⟨(R u7 Z1986 7),Z7336,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z295,Z4932,Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2241,(R Z7517 u104 104),Z2241,Z2241⟩,Z3454⟩,⟨⟨(R u74 Z490 74),Z5096,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R Z1389 u92 92),Z6758,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7784,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3757⟩,⟨⟨(R u7 Z723 7),(R Z5286 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z7024,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u117 Z2766 117) u125 125),Z4288⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4824,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u28 Z987 28),(R (R Z5541 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2044,Z7377,Z2044,Z2044⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z329 71),Z4968,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z5810 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2273 100),Z7612,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3517⟩,⟨⟨(R Z545 u79 79),Z5159,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6850,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2506 u104 104),Z7822,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3830⟩,⟨⟨(R u1 Z814 1),Z5364,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),Z7198,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u117 Z2854 117),(R Z4560 u109 109)⟩⟩,⟨⟨⟨Z162,Z4871,Z162,Z162⟩,⟨(R Z1048 u53 53),Z5715,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u121 Z2125 121),Z7437,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3333⟩,⟨⟨(R u71 Z363 71),Z5018,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u96 96),Z5850,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2291,Z7667,Z2291,Z2291⟩,Z3610⟩,⟨⟨(R u74 Z587 74),(R (R Z5191 u63 63) u127 127),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u62 Z1509 62),(R Z6912 u104 104),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2613,Z3878⟩,⟨⟨Z873,(R Z5390 u109 109),Z873,Z873⟩,⟨Z1817,(R Z7260 u104 104),Z1817,Z1817⟩,(R u57 Z2939 57),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4904,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u54 54),(R (R Z5752 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2198,Z7470,Z2198,Z2198⟩,Z3385⟩,⟨⟨(R u74 Z470 74),Z5066,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R Z1313 u10 10),Z6425,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u126 Z2388 126),Z7714,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3689⟩,⟨⟨(R Z675 u10 10),Z5229,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6975,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u116 (R u100 Z2700 100) 116),Z4128⟩,⟨⟨Z910,(R (R Z5417 u63 63) u127 127),Z910,Z910⟩,⟨Z1925,Z7287,Z1925,Z1925⟩,(R u121 Z2963 121),Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4791 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z968,Z5489,Z968,Z968⟩,⟨(R u7 Z1993 7),Z7340,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z305 7),Z4942,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5781,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2246,(R Z7534 u104 104),Z2246,Z2246⟩,Z3470⟩,⟨⟨Z503,(R (R Z5114 u63 63) u127 127),Z503,Z503⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6775,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2463,(R Z7790 u104 104),Z2463,Z2463⟩,Z3763⟩,⟨⟨Z771,Z5301,Z771,Z771⟩,⟨Z1706,Z7033,Z1706,Z1706⟩,(R (R u117 Z2771 117) u125 125),Z4307⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4856,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1002,(R (R Z5558 u63 63) u127 127),Z1002,Z1002⟩,⟨(R Z2055 u36 36),(R Z7383 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z335 7),Z4973,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5821 u109 109),Z1182,Z1182⟩,⟨(R u100 Z2277 100),Z7622,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3524⟩,⟨⟨Z553,(R Z5165 u109 109),Z553,Z553⟩,⟨Z1447,Z6863,Z1447,Z1447⟩,⟨(R u121 Z2541 121),Z7827,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨(R u65 Z840 65),(R (R Z5372 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z7221,Z1765,Z1765⟩,(R Z2876 u127 127),Z4616⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4884,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u117 Z1056 117),(R Z5725 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2157,Z7441,Z2157,Z2157⟩,Z3352⟩,⟨⟨Z387,(R Z5034 u109 109),Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R Z5862 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2348,(R Z7673 u104 104),Z2348,Z2348⟩,Z3617⟩,⟨⟨Z606,Z5201,Z606,Z606⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6926,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R u116 Z2643 116),Z3988⟩,⟨⟨Z882,(R (R (R Z5396 u63 63) u109 109) u127 127),Z882,Z882⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7265,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u57 Z2943 57),Z4735⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4911,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5759,Z1108,Z1108⟩,⟨Z2219,Z7476,Z2219,Z2219⟩,Z3422⟩,⟨⟨(R u74 Z477 74),Z5077,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u28 Z1344 28),(R Z6513 u104 104),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u126 Z2394 126),Z7719,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3694⟩,⟨⟨(R u74 Z685 74),(R Z5260 u109 109),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6985,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R u116 (R u100 Z2708 100) 116),Z4168⟩,⟨⟨Z914,Z5459,Z914,Z914⟩,⟨Z1937,Z7298,Z1937,Z1937⟩,(R u62 (R u57 Z2971 57) 62),Z4762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4768,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z5466,Z940,Z940⟩,⟨(R Z1973 u104 104),Z7306,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z270,Z4921,Z270,Z270⟩,⟨Z1121,(R Z5765 u109 109),Z1121,Z1121⟩,⟨Z2232,Z7485,Z2232,Z2232⟩,Z3430⟩,⟨⟨(R u74 Z482 74),Z5083,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1358,Z6723,Z1358,Z1358⟩,⟨Z2423,Z7727,Z2423,Z2423⟩,Z3716⟩,⟨⟨(R u7 Z707 7),Z5272,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z7005,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2746 117),Z4200⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4798 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R (R Z5498 u63 63) u127 127),Z973,Z973⟩,⟨(R u71 Z2018 71),Z7349,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z318 71),(R (R Z4951 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5794 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,Z7584,Z2255,Z2255⟩,Z3495⟩,⟨⟨Z522,Z5148,Z522,Z522⟩,⟨(R u28 Z1404 28),Z6800,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2487,Z7804,Z2487,Z2487⟩,Z3782⟩,⟨⟨Z795,(R (R Z5312 u63 63) u127 127),Z795,Z795⟩,⟨(R Z1734 u36 36),Z7185,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u126 Z2812 126),(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1012 116),Z5579,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u57 Z2095 57),Z7392,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u7 Z340 7),Z5007,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1205,(R Z5830 u109 109),Z1205,Z1205⟩,⟨(R u100 Z2282 100),Z7639,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3569⟩,⟨⟨(R u28 Z566 28),Z5176,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1470,(R Z6874 u104 104),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7836 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3866⟩,⟨⟨(R u65 Z851 65),Z5379,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1792 100),Z7241,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4892,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1076,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1076,Z1076⟩,⟨(R u74 Z2175 74),Z7457,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3372⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5046 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1271 121),Z6007,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 Z2360 62),Z7699,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3644⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z5208,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u32 Z1554 32),(R Z6941 u104 104),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2658,Z4052⟩,⟨⟨Z899,(R (R Z5402 u63 63) u127 127),Z899,Z899⟩,⟨Z1871,(R Z7273 u104 104),Z1871,Z1871⟩,(R u121 Z2949 121),Z4744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,(R (R Z5472 u63 63) u127 127),Z952,Z952⟩,⟨Z1977,Z7323,Z1977,Z1977⟩,(R u57 Z3022 57)⟩,⟨⟨Z292,Z4928,Z292,Z292⟩,⟨(R Z1127 u94 94),Z5769,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2238,Z7508,Z2238,Z2238⟩,Z3446⟩,⟨⟨(R u74 Z486 74),Z5092,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1385,Z6749,Z1385,Z1385⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7778,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3739⟩,⟨⟨(R u7 Z719 7),Z5279,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z7021,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2758 117),Z4276⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4807,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z981 28),(R (R Z5508 u63 63) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2023 71),Z7370,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z325 71),(R Z4958 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5801 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2270 100),Z7601,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3503⟩,⟨⟨(R Z541 u79 79),Z5155,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u28 Z1409 28),Z6823,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2502 u104 104),Z7814,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3827⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5332 u109 109),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1743,Z7195,Z1743,Z1743⟩,(R u126 Z2818 126),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,Z5710,Z1025,Z1025⟩,⟨(R u121 Z2117 121),Z7419,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3325⟩,⟨⟨(R u7 Z344 7),(R Z5013 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u96 96),Z5841,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z2286 100),Z7659,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3589⟩,⟨⟨Z577,Z5184,Z577,Z577⟩,⟨(R (R Z1498 u94 94) u125 125),Z6909,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2585 u54 54),Z7850,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3875⟩,⟨⟨Z859,Z5385,Z859,Z859⟩,⟨(R u100 Z1797 100),Z7245,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2928 u104 104),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4901,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1084,Z5745,Z1084,Z1084⟩,⟨Z2193,Z7467,Z2193,Z2193⟩,Z3380⟩,⟨⟨(R u65 Z431 65),Z5057,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z6067,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2367 62),Z7706,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3651⟩,⟨⟨Z652,(R (R Z5221 u63 63) u127 127),Z652,Z652⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6953,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R u116 Z2697 116),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z905,(R (R Z5411 u63 63) u127 127),Z905,Z905⟩,⟨(R u117 Z1909 117),(R Z7283 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2957 121),Z4752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4788,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R (R Z5480 u63 63) u127 127),Z964,Z964⟩,⟨(R u7 Z1987 7),Z7337,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3047 121)⟩,⟨⟨Z296,Z4935,Z296,Z296⟩,⟨(R u7 Z1135 7),Z5776,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z7518,Z2242,Z2242⟩,Z3456⟩,⟨⟨(R u74 Z491 74),Z5099,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1390 u92 92),Z6760,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2454,Z7786,Z2454,Z2454⟩,Z3759⟩,⟨⟨(R u7 Z725 7),Z5292,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z7026,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u117 Z2767 117) u125 125),Z4292⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4825 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z5543 u109 109),Z997,Z997⟩,⟨Z2046,Z7379,Z2046,Z2046⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z332 71),Z4969,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5814,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2274,(R Z7618 u104 104),Z2274,Z2274⟩,Z3519⟩,⟨⟨Z546,Z5160,Z546,Z546⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6852,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2507,(R Z7823 u104 104),Z2507,Z2507⟩,Z3833⟩,⟨⟨(R u1 Z817 1),(R Z5365 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1753 100),Z7199,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u117 Z2855 117),Z4568⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4874,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1049 u53 53),(R (R Z5716 u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2131 u109 109),Z7438,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3335⟩,⟨⟨(R u71 Z365 71),Z5019,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1233 u96 96),(R (R Z5852 u63 63) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2310,(R Z7668 u104 104),Z2310,Z2310⟩,Z3613⟩,⟨⟨(R Z597 u92 92),(R (R Z5192 u63 63) u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1510 62),Z6918,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2632,Z3879⟩,⟨⟨Z875,(R Z5392 u109 109),Z875,Z875⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7261,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u57 Z2940 57),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4906,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u54 54),Z5754,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2207,Z7473,Z2207,Z2207⟩,Z3386⟩,⟨⟨(R u74 Z472 74),Z5071,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u74 Z1322 74),Z6426,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u126 Z2390 126),Z7715,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3690⟩,⟨⟨(R Z678 u10 10),Z5230,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6976,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u116 (R u100 Z2702 100) 116),Z4152⟩,⟨⟨Z911,(R (R Z5430 u63 63) u127 127),Z911,Z911⟩,⟨Z1928,Z7289,Z1928,Z1928⟩,(R (R u121 Z2964 121) u125 125),Z4759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5492,Z969,Z969⟩,⟨(R u7 Z1995 7),Z7342,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z314 7),(R Z4944 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,Z7535,Z2248,Z2248⟩,Z3471⟩,⟨⟨Z506,Z5138,Z506,Z506⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6784,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2465,Z7791,Z2465,Z2465⟩,Z3775⟩,⟨⟨(R u32 Z772 32),(R (R Z5302 u63 63) u127 127),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1712,Z7173,Z1712,Z1712⟩,(R u126 (R u117 Z2800 117) 126),Z4308⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4857,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1003 116),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z2056 u36 36),Z7384,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u7 Z336 7),Z4977,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 Z1193 32),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2278,(R Z7623 u104 104),Z2278,Z2278⟩,Z3528⟩,⟨⟨(R u28 Z554 28),(R Z5169 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1450,(R Z6869 u104 104),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7829,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3860⟩,⟨⟨(R u65 Z843 65),Z5373,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z7223,Z1782,Z1782⟩,Z2878,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨Z181,Z4887,Z181,Z181⟩,⟨(R u117 Z1058 117),(R Z5726 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2159 u10 10),Z7443,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3353⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5866,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),Z7674,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3620⟩,⟨⟨Z609,Z5202,Z609,Z609⟩,⟨(R u62 Z1518 62),(R Z6927 u104 104),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u116 Z2645 116),Z4028⟩,⟨⟨Z885,Z5397,Z885,Z885⟩,⟨(R u100 Z1859 100),Z7266,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z2944 57),Z4736⟩⟩,⟨⟨⟨Z247,(R Z4913 u109 109),Z247,Z247⟩,⟨Z1109,(R (R Z5760 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2222,Z7478,Z2222,Z2222⟩,Z3424⟩,⟨⟨(R u74 Z478 74),Z5078,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u28 Z1346 28),(R Z6515 u104 104),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2396 u109 109),Z7720,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3696⟩,⟨⟨(R u74 Z689 74),Z5266,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6986,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u116 (R u100 Z2709 100) 116),(R (R Z4185 u63 63) u127 127)⟩,⟨⟨Z915,Z5462,Z915,Z915⟩,⟨(R Z1948 u54 54),Z7300,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u62 (R u57 Z2972 57) 62),Z4763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22467 ok22467)
