import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30420 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8412580074508629049372) (lf 286725) (lf 286725)) (node (lf 12550774955) (lf 8560036922513145774088) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027648652) (lf 1044939579503476798) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007253)) (node (node (lf 113261375897744) (lf 8412697187890150195264) (lf 113261375897744) (lf 113261375897744)) (node (lf 864788446912544912) (lf 855785093665898508) (lf 864788446912544912) (lf 864788446912544912)) (lf 1777753) (lf 3383707)) (node (node (lf 120409073885339) (lf 139653412798566) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 855785094336987158) (lf 35738356162593) (lf 35738356162593)) (lf 12986944728738600517712) (lf 3195205)) (node (node (lf 864779649745649808) (lf 134705074077790) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13893165251) (lf 999900283352629284) (lf 13893165251) (lf 13893165251)) (lf 9076843046387410583718) (lf 3416479))) (node (node (node (lf 2483101701) (lf 9150593952646429409308) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 8191237149027105013768) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 972891881070067792) (lf 13893198023) (lf 13893198023)) (lf 9187586568371679461560)) (node (node (lf 10805715081) (lf 116561923440716) (lf 10805715081) (lf 10805715081)) (node (lf 16644571321) (lf 828750302298767380) (lf 16644571321) (lf 16644571321)) (lf 104576584816600607743361050) (lf 3293455)) (node (node (lf 86322065875085) (lf 1103463281961631756) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695665) (lf 936849887898239002) (lf 141300197695665) (lf 141300197695665)) (lf 1859683) (lf 3293521)) (node (node (lf 12013887651) (lf 7453115184498247565320) (lf 12013887651) (lf 12013887651)) (node (lf 14027366537) (lf 7305703377987562766374) (lf 14027366537) (lf 14027366537)) (lf 16040878283) (lf 139648446742556))) (node (node (node (lf 13221798021) (lf 119858310889516) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 6272559594774731063308) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 8560289158177139441734) (lf 123709085556881) (lf 123709085556881)) (lf 2089087)) (node (node (lf 12013723795) (lf 8486511196778003169364) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844155546) (lf 855785094202769428) (lf 855787295844155546) (lf 855787295844155546)) (lf 6510321693) (lf 3293473)) (node (node (lf 6375612447) (lf 1103500666968145956) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 828759099197227040) (lf 15235326147) (lf 15235326147)) (lf 13134550210374361710628) (lf 3408225)) (node (node (lf 125355869642884) (lf 6051207670890045292552) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175256455500821782594) (lf 8191264187117543702566) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 1941677) (lf 139650862661696))) (node (node (node (lf 112711552966797) (lf 9150539925943575281722) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 6051252709085342334988) (lf 16040452267) (lf 16040452267)) (lf 12544200349672429617172) (lf 1153061708313116862)) (node (node (lf 1237015) (lf 139652607492186) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 8191048005539336503318) (lf 8523341855) (lf 8523341855)) (lf 140202833862863) (lf 3522869)) (node (node (lf 14966841503) (lf 1103490771766001706) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 828753601907441700) (lf 117111747289283) (lf 117111747289283)) (lf 61029942616103) (lf 3482023)) (node (node (lf 7046832165) (lf 8560009900915381501960) (lf 7046832165) (lf 7046832165)) (node (lf 51132727140421) (lf 999900284157935664) (lf 51132727140421) (lf 51132727140421)) (lf 140203773452463) (lf 139652607492186)))) (node (node (node (node (lf 548899) (lf 8412634117704157593628) (lf 548899) (lf 548899)) (node (lf 837765199746654370) (lf 7969786148149640167432) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6376005711) (lf 936856486981271620) (lf 6376005711) (lf 6376005711)) (lf 139654621749478)) (node (node (lf 3288473613) (lf 9371954901322555981888) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 936849886958714892) (lf 12550824083) (lf 12550824083)) (lf 66526963769429) (lf 3260681)) (node (node (lf 837756402579759250) (lf 1103472077786349576) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691421873) (lf 1044936278686892054) (lf 106115691421873) (lf 106115691421873)) (lf 123710025179297) (lf 3211591)) (node (node (lf 1008911880453079184) (lf 1103509465343000646) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027382981) (lf 8191237164420267802660) (lf 14027382981) (lf 14027382981)) (lf 66527500755045) (lf 3359103))) (node (node (node (lf 4630618117) (lf 7527109346167288709164) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 7969903241739952013320) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1044953873154637912) (lf 16040714439) (lf 16040714439)) (lf 1007675)) (node (node (lf 14027071633) (lf 9150566957436944203852) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 7010501419716539875348) (lf 1531963) (lf 1531963)) (lf 122610245001371) (lf 3227925)) (node (node (lf 103914654638229) (lf 1103509461450686476) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602264933595545776) (lf 6125057710773940551712) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15504023779) (lf 3490133)) (node (node (lf 303139) (lf 5534689829625983565832) (lf 303139) (lf 303139)) (node (lf 15638143185) (lf 882806693175001126) (lf 15638143185) (lf 15638143185)) (lf 130857723248842) (lf 125355869110316))) (node (node (node (lf 9664798852) (lf 125355869110316) (lf 9664798852) (lf 9664798852)) (node (lf 3154468903) (lf 7231790286609372577804) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8560289163674697580624) (lf 6107603027) (lf 6107603027)) (lf 1720444884831944766)) (node (node (lf 7748434236364146507923) (lf 9150611997831264501844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 972878684514615316) (lf 12685107357) (lf 12685107357)) (lf 1826911) (lf 3162411)) (node (node (lf 4228112407) (lf 1103475378334548006) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 936849888300892192) (lf 14161633475) (lf 14161633475)) (lf 130307766132933) (lf 3375461)) (node (node (lf 11678310562) (lf 7010438362724686807048) (lf 11678310562) (lf 11678310562)) (node (lf 13893214411) (lf 8191327237512327004198) (lf 13893214411) (lf 13893214411)) (lf 1957999) (lf 126457528238156))) (node (node (node (lf 918828892453732493) (lf 123157785346106) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8781505959783715651750) (lf 8191075021639542636556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311307415701) (lf 17249067201)) (node (node (lf 1237138) (lf 9150612004428334268512) (lf 1237138) (lf 1237138)) (node (lf 140200686117051) (lf 7010483406417541988374) (lf 140200686117051) (lf 140200686117051)) (lf 1144037465621479630) (lf 3359035)) (node (node (lf 10625612834976808796176) (lf 1103489672657010736) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369609413) (lf 8191102056431446442020) (lf 15369609413) (lf 15369609413)) (lf 13208337187768711561254) (lf 3252619)) (node (node (lf 1333122666856742920) (lf 7305649318299359805448) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 59928820162573) (lf 8191237171017337569328) (lf 59928820162573) (lf 59928820162573)) (lf 2007267) (lf 136354475212896)))) (node (node (node (node (lf 1597573) (lf 8412670146501176623132) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 936849886690279432) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 936857586492899398) (lf 7449731147) (lf 7449731147)) (lf 25233924184)) (node (node (lf 5435957257) (lf 126456722931776) (lf 5435957257) (lf 5435957257)) (node (lf 20669825044) (lf 5903633724897170210836) (lf 20669825044) (lf 20669825044)) (lf 16711885013) (lf 3244301)) (node (node (lf 1286173) (lf 1103486371437723656) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 8191210135125922136086) (lf 141300197744825) (lf 141300197744825)) (lf 123709622460577) (lf 3162443)) (node (node (lf 2886000675) (lf 1103512766159634536) (lf 2886000675) (lf 2886000675)) (node (lf 14564335815) (lf 8560226089090658467876) (lf 14564335815) (lf 14564335815)) (lf 136904835916005) (lf 3506559))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 8191327221019652587528) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513254010252525584) (lf 1071984267011932264) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 208915397443676)) (node (node (lf 1543675923) (lf 125358016593996) (lf 1543675923) (lf 1543675923)) (node (lf 1414197357163397146) (lf 6494001592850987663380) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 122060489179290) (lf 3195163)) (node (node (lf 846764701413228692) (lf 1103478675795738646) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602263833815416992) (lf 8191093047033168429088) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1892579) (lf 3277145)) (node (node (lf 6778363941) (lf 6124985639985762959368) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874766020804) (lf 972878685722574886) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 130857051963562) (lf 125356808634426))) (node (node (node (lf 9887797121270329483268) (lf 139649520484396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7449468967) (lf 7969660049559096819724) (lf 7449468967) (lf 7449468967)) (lf 14295916691) (lf 141304358756543)) (node (node (lf 117108525670547) (lf 8412724223781565628506) (lf 117108525670547) (lf 117108525670547)) (node (lf 864795044787617948) (lf 7674755343157132083220) (lf 864795044787617948) (lf 864795044787617948)) (lf 69825498701903) (lf 3309867)) (node (node (lf 10805829783) (lf 1103489671985922086) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 7969903254934091546656) (lf 55531042086981) (lf 55531042086981)) (lf 9003074085041039229124) (lf 3359079)) (node (node (lf 126455515504802) (lf 828747002958528520) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698537163) (lf 972878685991010346) (lf 14698537163) (lf 14698537163)) (lf 13503584176538181550126) (lf 126458065109076))) (node (node (node (lf 647215) (lf 9371972912422530613306) (lf 647215) (lf 647215)) (node (lf 4362477615) (lf 828753600296828940) (lf 4362477615) (lf 4362477615)) (lf 1098995421161226388) (lf 1157564758855778496)) (node (node (lf 10404368998033204142098) (lf 136354475212896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 140200551866527) (lf 828752501456273430) (lf 140200551866527) (lf 140200551866527)) (lf 1144037465621381278) (lf 3309887)) (node (node (lf 10625756967207516209168) (lf 1103503966308384816) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15369543813) (lf 7305703376888051138596) (lf 15369543813) (lf 15369543813)) (lf 131407277777063) (lf 3449251)) (node (node (lf 10994520702001000833058) (lf 8560027915313891016712) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 112713566560397) (lf 7969930285327948841008) (lf 112713566560397) (lf 112713566560397)) (lf 2023635) (lf 136354743648356)))) (node (node (node (node (lf 106663500726404) (lf 8412697168098940895260) (lf 106663500726404) (lf 106663500726404)) (node (lf 97318390292645) (lf 1071957875511640072) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 1071965575314260038) (lf 14027448523) (lf 14027448523)) (lf 136904835801273)) (node (node (lf 9731940489) (lf 9372062987713613070400) (lf 9731940489) (lf 9731940489)) (node (lf 20804255766) (lf 6125012668180596998164) (lf 20804255766) (lf 20804255766)) (lf 51133398212635) (lf 3162383)) (node (node (lf 18143888187405) (lf 1103500665089097736) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 828750302701420570) (lf 106115557171377) (lf 106115557171377)) (lf 1013431976446263456) (lf 3178833)) (node (node (lf 15235063971) (lf 6051162634893771505672) (lf 15235063971) (lf 15235063971)) (node (lf 14564253833) (lf 8781650068370359042084) (lf 14564253833) (lf 14564253833)) (lf 136355080093924) (lf 119857237147676))) (node (node (node (lf 11074117765) (lf 9371864818334892130348) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 5682263784414951669772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 7969930296323065118788) (lf 123709085573325) (lf 123709085573325)) (lf 2007277)) (node (node (lf 10403094675) (lf 8412697198885266473044) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 828755799856988180) (lf 105015911211163) (lf 105015911211163)) (lf 6241869901) (lf 3178785)) (node (node (lf 1302559) (lf 1103478676735262756) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 7305658338692754096160) (lf 5033746499) (lf 5033746499)) (lf 1876069) (lf 3490139)) (node (node (lf 125355869642914) (lf 7305577260705321746440) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874766020744) (lf 8560145025396877279270) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 7315497005) (lf 116561118134336))) (node (node (node (lf 112711552868493) (lf 9150449853951027707962) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 5903633720499123699724) (lf 12819243183) (lf 12819243183)) (lf 1744981) (lf 140203773386943)) (node (node (lf 116558702747794) (lf 125358956118106) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956091) (lf 6493947550754970746902) (lf 69823350956091) (lf 69823350956091)) (lf 105785658228184424664121374) (lf 3375413)) (node (node (lf 12819095707) (lf 1103509463195516966) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565911115702276) (lf 8560262115688654241824) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 9003074085041038983332) (lf 3244399)) (node (node (lf 3288653833) (lf 6051252706886319079432) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921925) (lf 891813893100847152) (lf 44535388921925) (lf 44535388921925)) (lf 16040911023) (lf 123159932829786))) (node (node (node (lf 1695889) (lf 9372062984415078187066) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 828759097855049740) (lf 106114751766673) (lf 106114751766673)) (lf 6376071191) (lf 3227907)) (node (node (lf 102815008792731) (lf 9371981942711529554020) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371810785588751483038) (lf 828753600967917590) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332690018337) (lf 3440961)) (node (node (lf 106113677893777) (lf 134703463465030) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 855785095276511268) (lf 125908377182341) (lf 125908377182341)) (lf 131407143297191) (lf 3187075)) (node (node (lf 102816082665643) (lf 7305658325498614562824) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 891817192172601406) (lf 130305886822541) (lf 130305886822541)) (lf 1728691) (lf 2031736))))) (node (node (node (node (node (lf 548869) (lf 7822338307344378200092) (lf 548869) (lf 548869)) (node (lf 11745452195) (lf 828759097586614280) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1071961177267748926) (lf 1695823) (lf 1695823)) (lf 17114800375)) (node (node (lf 1187857) (lf 8486511185782886891584) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 882806691430170636) (lf 105564995960976) (lf 105564995960976)) (lf 6510288981) (lf 3178761)) (node (node (lf 102815008776339) (lf 139654620758136) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223028272) (lf 936849887629803542) (lf 175926223028272) (lf 175926223028272)) (lf 12986944728738600517664) (lf 3227973)) (node (node (lf 1008894837821505680) (lf 134705745166440) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503777987) (lf 1044936279626416164) (lf 15503777987) (lf 15503777987)) (lf 9076870068535266164902) (lf 3441021))) (node (node (node (lf 4630585349) (lf 125354795368476) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059277) (lf 7969885227341442498568) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 999913478834339920) (lf 14966972619) (lf 14966972619)) (lf 9445854496202495295672)) (node (node (lf 11879456905) (lf 9150539935839179931724) (lf 11879456905) (lf 11879456905)) (node (lf 2031801) (lf 6125057704176870785044) (lf 2031801) (lf 2031801)) (lf 104576584825607806998102042) (lf 3326223)) (node (node (lf 103914386186389) (lf 1103473177566429196) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695649) (lf 972878684917268506) (lf 141300197695649) (lf 141300197695649)) (lf 6913040483) (lf 3342673)) (node (node (lf 15235113123) (lf 7674476113383164837896) (lf 15235113123) (lf 15235113123)) (node (lf 15638143173) (lf 7969786164642314584102) (lf 15638143173) (lf 15638143173)) (lf 16040878251) (lf 105564659515436))) (node (node (node (lf 7231862348606289805445) (lf 8412724198492798189612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 6493920523659648335884) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 8781650087062056714310) (lf 15101206673) (lf 15101206673)) (lf 69826438225983)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (node (lf 846779546229620890) (lf 882806691967041556) (lf 846779546229620890) (lf 846779546229620890)) (lf 6241820749) (lf 3326241)) (node (node (lf 2080595991) (lf 1103503965503078436) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8560081971703559094304) (lf 13624729795) (lf 13624729795)) (lf 13134568226422339960868) (lf 3440993)) (node (node (lf 1368103) (lf 6124994647185017716744) (lf 1368103) (lf 1368103)) (node (lf 1486230763086635074) (lf 7969930279830390702118) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 15906676941) (lf 119860458373196))) (node (node (node (lf 774704907479523460) (lf 8412697184591615311930) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226791) (lf 6125039685380314759180) (lf 12819226791) (lf 12819226791)) (lf 119311307530437) (lf 1148553160883421374)) (node (node (lf 2080563219) (lf 9372063002007264231514) (lf 2080563219) (lf 2080563219)) (node (lf 96114251527134608856825886) (lf 8559982887014198624278) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 140202833862815) (lf 3359031)) (node (node (lf 8191210140627843104918) (lf 1103503965905731626) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 7305658340891777351716) (lf 125907840311491) (lf 125907840311491)) (lf 57731273252903) (lf 3359091)) (node (node (lf 7046733833) (lf 6125057697579801018376) (lf 7046733833) (lf 7046733833)) (node (lf 59928820162629) (lf 1044936280431722544) (lf 59928820162629) (lf 59928820162629)) (lf 1144045712428351662) (lf 125359358771296)))) (node (node (node (node (lf 1161964990027153412) (lf 9150503880653881835548) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1417261) (lf 8560081958509419560968) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 999906881764573252) (lf 7449747535) (lf 7449747535)) (lf 2039929)) (node (node (lf 5435957261) (lf 8486529200181396406336) (lf 5435957261) (lf 5435957261)) (node (lf 102266595197074) (lf 999900281742016524) (lf 102266595197074) (lf 102266595197074)) (lf 1549304248956297300) (lf 3326217)) (node (node (lf 981871590655615122) (lf 1103473177297993736) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691421857) (lf 1071957876451164182) (lf 106115691421857) (lf 106115691421857)) (lf 141302345490641) (lf 3227975)) (node (node (lf 1008911880453062800) (lf 1103512763877933126) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564253893) (lf 7969885242734605287460) (lf 14564253893) (lf 14564253893)) (lf 7047274597) (lf 3383707))) (node (node (node (lf 4630683653) (lf 8412553061706957799468) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 7969930263337716285448) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1071975470918910040) (lf 16040845519) (lf 16040845519)) (lf 1007725)) (node (node (lf 14027202705) (lf 8412724216084984234060) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 7305649324896429572116) (lf 34638576050203) (lf 34638576050203)) (lf 120410684874907) (lf 3277077)) (node (node (lf 103914654638221) (lf 1103473178103300116) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545760) (lf 6493992592248802672672) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1876195) (lf 3539285)) (node (node (lf 368677) (lf 5682263782215928414216) (lf 368677) (lf 368677)) (node (lf 14564335753) (lf 891813892429758502) (lf 14564335753) (lf 14564335753)) (lf 130857723248810) (lf 1409068))) (node (node (node (lf 1155085) (lf 9371972904725949218860) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 7305577262904345001996) (lf 4228243499) (lf 4228243499)) (node (lf 745555) (lf 8560289168072744091736) (lf 745555) (lf 745555)) (lf 141304358953199)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 999900282278887444) (lf 12953559213) (lf 12953559213)) (lf 6510338139) (lf 3195179)) (node (node (lf 6375596055) (lf 1103478676869480486) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 972878685319921696) (lf 15235375299) (lf 15235375299)) (lf 130307766132901) (lf 3391845)) (node (node (lf 126455515504802) (lf 7969669054559328321544) (lf 126455515504802) (lf 126455515504802)) (node (lf 13758980291) (lf 8560289140584953397286) (lf 13758980291) (lf 13758980291)) (lf 1648386740300070990) (lf 1671244))) (node (node (node (lf 253969) (lf 9150593969139103825978) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 6125057699778824273932) (lf 1450033) (lf 1450033)) (lf 1098997070630109380) (lf 17249018081)) (node (node (lf 1294487) (lf 9371972933313251541088) (lf 1294487) (lf 1294487)) (node (lf 140200686117039) (lf 6125057705276382412822) (lf 140200686117039) (lf 140200686117039)) (lf 1008928926708908190) (lf 3391803)) (node (node (lf 10625756950164884652048) (lf 1103490772168654896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13758931077) (lf 8560036937906308562980) (lf 13758931077) (lf 13758931077)) (lf 128108608643239) (lf 3375481)) (node (node (lf 1333122667527831560) (lf 7674584199774221926408) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 114912724082885) (lf 8191246178216592326704) (lf 114912724082885) (lf 114912724082885)) (lf 2007251) (lf 139653010145376)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 972878683709308936) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989319) (lf 972886383511928902) (lf 6375989319) (lf 6375989319)) (lf 206716307046488)) (node (node (lf 3288604689) (lf 9371981922920320254016) (lf 3288604689) (lf 3288604689)) (node (lf 20669825044) (lf 6051207677487115059220) (lf 20669825044) (lf 20669825044)) (lf 16711950553) (lf 3260685)) (node (node (lf 18143888236565) (lf 1103489669972656136) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 8560226081394077073430) (lf 106115691323553) (lf 106115691323553)) (lf 141302345441441) (lf 3195211)) (node (node (lf 11208532131) (lf 5460866824533992112136) (lf 11208532131) (lf 11208532131)) (node (lf 15638077639) (lf 8191327236412815376420) (lf 15638077639) (lf 15638077639)) (lf 15638257893) (lf 3539327))) (node (node (node (lf 11074084997) (lf 7822338316140471222316) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 8560262102494514708488) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1513262256791076880) (lf 7969885257028256448574) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2105589)) (node (node (lf 1812111379) (lf 126457528238156) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559979) (lf 828753600833699860) (lf 105016045559979) (lf 105016045559979)) (lf 120410617757850) (lf 3244315)) (node (node (lf 846764701413228684) (lf 1103478676466827296) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1597507) (lf 8560027928508030550048) (lf 1597507) (lf 1597507)) (lf 15504007331) (lf 3359067)) (node (node (lf 125905692565667) (lf 6493920521460625080328) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882010476680) (lf 999900283486847014) (lf 972891882010476680) (lf 972891882010476680)) (lf 1941613) (lf 1523770))) (node (node (node (lf 9887797121271134814221) (lf 8265006138411358617658) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 7449600047) (lf 8191020978444014092300) (lf 7449600047) (lf 7449600047)) (lf 14698569923) (lf 140204310388959)) (node (node (lf 117108525670533) (lf 8486511200076538052698) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 8560262109091584475156) (lf 1564735) (lf 1564735)) (lf 69825498701855) (lf 3326251)) (node (node (lf 12819112095) (lf 1103490771497566246) (lf 12819112095) (lf 12819112095)) (node (lf 11953868503918561476612) (lf 8191264183819008819232) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9003074085041039229092) (lf 3178861)) (node (node (lf 3288653861) (lf 7010456377123196321800) (lf 3288653861) (lf 3288653861)) (node (lf 14698504387) (lf 999900283755282474) (lf 14698504387) (lf 14698504387)) (lf 13503584176538181550126) (lf 1736788))) (node (node (node (lf 1216014783430770704) (lf 126456320278586) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 4362477613) (lf 7674593209172499939340) (lf 4362477613) (lf 4362477613)) (lf 1098997070629994644) (lf 3162371)) (node (node (lf 10404369013426501156891) (lf 139653010145376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 864796144299262110) (lf 7969732112650693017622) (lf 864796144299262110) (lf 864796144299262110)) (lf 1144036915530023070) (lf 3350935)) (node (node (lf 106113677910173) (lf 1103509463866605616) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377247941) (lf 7969786163542802956324) (lf 125908377247941) (lf 125908377247941)) (lf 128108608413863) (lf 3473785)) (node (node (lf 1342097980676988962) (lf 6494001586253917896712) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 130305886871693) (lf 8191291214212866113584) (lf 130305886871693) (lf 130305886871693)) (lf 2023603) (lf 139653278580836)))) (node (node (node (node (lf 1089541) (lf 119857237147676) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 8560145008904202862600) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 936859785516154954) (lf 14027448519) (lf 14027448519)) (lf 9445854497302812360920)) (node (node (lf 10805715085) (lf 8043735291414593568844) (lf 10805715085) (lf 10805715085)) (node (lf 20804059158) (lf 828747003763834900) (lf 20804059158) (lf 20804059158)) (lf 52232909840411) (lf 3211535)) (node (node (lf 51129505521677) (lf 1103503963624030216) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557171361) (lf 7010483408616565243930) (lf 106115557171361) (lf 106115557171361)) (lf 1153045214564909216) (lf 3211601)) (node (node (lf 11476983971) (lf 6124949611188743929864) (lf 11476983971) (lf 11476983971)) (node (lf 15637995657) (lf 828755801064947750) (lf 15637995657) (lf 15637995657)) (lf 16040960203) (lf 125354795368476))) (node (node (node (lf 13221601413) (lf 8412670155297269645356) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 5903624713299868942348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206735) (lf 8560262135479863541828) (lf 15101206735) (lf 15101206735)) (lf 2007229)) (node (node (lf 12013707411) (lf 119860995244116) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 828759098391920660) (lf 102816351084699) (lf 102816351084699)) (lf 6241869853) (lf 3211553)) (node (node (lf 2214846491) (lf 134702523777060) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 7674593220167616217120) (lf 13356277955) (lf 13356277955)) (lf 59930430971973) (lf 3162463)) (node (node (lf 1026915284114751620) (lf 7969660047360073564168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874766004360) (lf 8191237165519779430438) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1639370194458083372) (lf 123158187999296))) (node (node (node (lf 95118293049477) (lf 112162668904506) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 6051225687487578062860) (lf 16040468655) (lf 16040468655)) (lf 48933972254741) (lf 1153061708850118878)) (node (node (lf 116558232961156) (lf 9371972930014716657754) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523358271) (lf 828747003898052630) (lf 8523358271) (lf 8523358271)) (lf 123710025195727) (lf 3391797)) (node (node (lf 14966579355) (lf 1103512761730449446) (lf 14966579355) (lf 14966579355)) (node (lf 13758931139) (lf 8560289137286418513952) (lf 13758931139) (lf 13758931139)) (lf 1892455) (lf 3285391)) (node (node (lf 7046832167) (lf 6125039683181291503624) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921869) (lf 909828291610361904) (lf 44535388921869) (lf 44535388921869)) (lf 17114718415) (lf 125358956118106))) (node (node (node (lf 1433759) (lf 112163071557696) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 7674638245168773726220) (lf 864788446912544912) (lf 864788446912544912)) (lf 5973270551) (lf 3318163)) (node (node (lf 120407194837147) (lf 136354743648356) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019871287591070) (lf 828759098526138390) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 53332689952801) (lf 3522881)) (node (node (lf 123705863938193) (lf 134704134553680) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 891813892295540772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266394310) (lf 3219847)) (node (node (lf 11745468587) (lf 7674593206973476683784) (lf 11745468587) (lf 11745468587)) (node (lf 1062963875027697860) (lf 936853188446388286) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1108019663920054450) (lf 2080894))))) (node (node (node (node (node (lf 286739) (lf 8043699236229295472668) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 7010555456314998652936) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 891820490707484740) (lf 5436465227) (lf 5436465227)) (lf 16712130791)) (node (node (lf 1140957193) (lf 123158187999296) (lf 1140957193) (lf 1140957193)) (node (lf 105564995944592) (lf 891813890684928012) (lf 105564995944592) (lf 105564995944592)) (lf 8120901717) (lf 3211529)) (node (node (lf 120409073901723) (lf 1103458883646619656) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028256) (lf 972878684648833046) (lf 175926223028256) (lf 175926223028256)) (lf 123710025179345) (lf 3342661)) (node (node (lf 1008911880453079196) (lf 134706147819630) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503843527) (lf 1071957877390688292) (lf 15503843527) (lf 15503843527)) (lf 9076870067985174806694) (lf 3506557))) (node (node (node (lf 1409392645) (lf 126454307012636) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511141) (lf 8560181037701221892104) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 1044949475108126800) (lf 16040714443) (lf 16040714443)) (lf 1040507)) (node (node (lf 14026940553) (lf 8265123241897275113548) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 6493992585651732906004) (lf 16644571321) (lf 16644571321)) (lf 122610245066955) (lf 3178773)) (node (node (lf 103914386186381) (lf 1103478675124649996) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197630113) (lf 999900282681540634) (lf 141300197630113) (lf 141300197630113)) (lf 6778806307) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 8190984947447971807240) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564237449) (lf 8560081975002093977638) (lf 14564237449) (lf 14564237449)) (lf 16040681643) (lf 116559775957036))) (node (node (node (lf 1122313) (lf 123156845821996) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 828743704692031500) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 8191327257303536304202) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1720444884832075870)) (node (node (lf 12013756563) (lf 9150593983432754987092) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 891813891221798932) (lf 12953559227) (lf 12953559227)) (lf 6241820701) (lf 3408169)) (node (node (lf 4228112411) (lf 1103509463061299236) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 891813892027105312) (lf 14161600707) (lf 14161600707)) (lf 128108474425541) (lf 3490145)) (node (node (lf 319523) (lf 6493929528659879837704) (lf 319523) (lf 319523)) (node (lf 1486237360290619458) (lf 8191291208715307974694) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 15906676909) (lf 123158993305676))) (node (node (node (lf 918820095555379332) (lf 119859250413626) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452263) (lf 828750301761896460) (lf 16040452263) (lf 16040452263)) (lf 119311307530389) (lf 17249067257)) (node (node (lf 10604437650) (lf 8486529217773582450784) (lf 10604437650) (lf 10604437650)) (node (lf 106115691405487) (lf 6125039690877872898070) (lf 106115691405487) (lf 106115691405487)) (lf 140202699612367) (lf 3424567)) (node (node (lf 1318945) (lf 1103512761998884906) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 7674593222366639472676) (lf 125908377182403) (lf 125908377182403)) (lf 61029808365639) (lf 3424627)) (node (node (lf 7046832137) (lf 6493992579054663139336) (lf 7046832137) (lf 7046832137)) (node (lf 44535388872717) (lf 1071957878195994672) (lf 44535388872717) (lf 44535388872717)) (lf 203417839222866) (lf 126458870415456)))) (node (node (node (node (lf 1204357) (lf 8043735265026314502172) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 855785093397463048) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1071964475802632260) (lf 5302214727) (lf 5302214727)) (lf 206716307046488)) (node (node (lf 2214731785) (lf 125357211287616) (lf 2214731785) (lf 2214731785)) (node (lf 2523172) (lf 1044936278015803404) (lf 2523172) (lf 2523172)) (lf 15101272277) (lf 3178765)) (node (node (lf 981886983952629915) (lf 1103478674856214536) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691389105) (lf 7305766419586253045782) (lf 106115691389105) (lf 106115691389105)) (lf 123710025113761) (lf 3293511)) (node (node (lf 1335331) (lf 1103509466014089296) (lf 1335331) (lf 1335331)) (node (lf 15637995717) (lf 8191246171619522560036) (lf 15637995717) (lf 15637995717)) (lf 8121032807) (lf 3408255))) (node (node (node (lf 4630814725) (lf 102266124582956) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 8191291192222633558024) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1044957171689521246) (lf 1712209) (lf 1712209)) (lf 1007709)) (node (node (lf 7674638256168252833928) (lf 123158993305676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414197357364863018) (lf 7969732111551181389844) (lf 1414197357364863018) (lf 1414197357364863018)) (lf 122060489244874) (lf 3326229)) (node (node (lf 103914386137229) (lf 134702523645972) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595480224) (lf 7231862355198526914592) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15369789635) (lf 3211609)) (node (node (lf 6778363941) (lf 5903624711100845686792) (lf 6778363941) (lf 6778363941)) (node (lf 15638077577) (lf 909828290939273254) (lf 15638077577) (lf 15638077577)) (lf 130857723052202) (lf 136350985551916))) (node (node (node (lf 9887652997286160605188) (lf 126455380754476) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7449468971) (lf 7453151215494289850380) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 8781695136252470034526) (lf 14698586323) (lf 14698586323)) (lf 141304358887647)) (node (node (lf 5704491029) (lf 136353669906516) (lf 5704491029) (lf 5704491029)) (node (lf 12953559197) (lf 1044936278552674324) (lf 12953559197) (lf 12953559197)) (lf 69825498701915) (lf 3244331)) (node (node (lf 6375858207) (lf 134702523793446) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 999900283084193824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108474179749) (lf 3457381)) (node (node (lf 15436406946) (lf 8559964864919107715080) (lf 15436406946) (lf 15436406946)) (node (lf 14698520779) (lf 8781650069469870669862) (lf 14698520779) (lf 14698520779)) (lf 1648378493358686254) (lf 119860995244116))) (node (node (node (lf 385041) (lf 9371954898024021098554) (lf 385041) (lf 385041)) (node (lf 3288719405) (lf 8560027917512914272268) (lf 3288719405) (lf 3288719405)) (lf 1098997070630109332) (lf 17249018049)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 6272631657866327261206) (lf 140200686117023) (lf 140200686117023)) (lf 1144037465621479582) (lf 3440955)) (node (node (lf 87046201075363972919820304) (lf 1103496269726875696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369674949) (lf 7010528450110397169700) (lf 15369674949) (lf 15369674949)) (lf 135805726957799) (lf 3408249)) (node (node (lf 1400875) (lf 7969732104954111623176) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 7969903263730184568880) (lf 130306155323595) (lf 130306155323595)) (lf 2007219) (lf 126459138850916)))) (node (node (node (node (lf 1597587) (lf 9150539909450900865052) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 999900281473581064) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 999907981276201030) (lf 7449731143) (lf 7449731143)) (lf 141303956300009)) (node (node (lf 5436088337) (lf 136352327729216) (lf 5436088337) (lf 5436088337)) (node (lf 4228177943) (lf 828744804740546580) (lf 4228177943) (lf 4228177943)) (lf 136354476007636) (lf 3293453)) (node (node (lf 18143888236557) (lf 1103490769484300296) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 6051252716781923729434) (lf 141300197744817) (lf 141300197744817)) (lf 141302345375905) (lf 3244363)) (node (node (lf 11476967587) (lf 5682227753418909384712) (lf 11476967587) (lf 11476967587)) (node (lf 14027382921) (lf 8560262117887677497380) (lf 14027382921) (lf 14027382921)) (lf 16712016103) (lf 94568469331996))) (node (node (node (lf 13221568645) (lf 8265060173910305767468) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 8560289124092278980616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513262256791060496) (lf 8191246185913173721150) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 2105581)) (node (node (lf 1812127763) (lf 139651667968076) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 7010510426915794632724) (lf 105015911276715) (lf 105015911276715)) (lf 6510321755) (lf 3277083)) (node (node (lf 846763051944411276) (lf 1103473179177041956) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4765294659) (lf 6494001599448057430048) (lf 4765294659) (lf 4765294659)) (lf 1859779) (lf 3391835)) (node (node (lf 125905692565637) (lf 828743704423596040) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476048404616) (lf 1044936279760633894) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 7315693645) (lf 139650460008506))) (node (node (node (lf 95118293082253) (lf 8412580091001303466042) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 8559955859918876213260) (lf 11879702699) (lf 11879702699)) (lf 14698569875) (lf 140204310388927)) (node (node (lf 85771907383428) (lf 123159932829786) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592315) (lf 5903651740395191353366) (lf 4362592315) (lf 4362592315)) (lf 8523604059) (lf 3457325)) (node (node (lf 14966595743) (lf 1103492970520854566) (lf 14966595743) (lf 14966595743)) (node (lf 11953940561512599404548) (lf 8560226086891635212320) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9003056068993060733092) (lf 3162479)) (node (node (lf 2617548809) (lf 7305604282303086018568) (lf 2617548809) (lf 2617548809)) (node (lf 981897982156300482) (lf 1044936280029069354) (lf 981897982156300482) (lf 981897982156300482)) (lf 17114718439) (lf 136353669906516))) (node (node (node (lf 1302673) (lf 9371981919621785370682) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 8191102043237306908684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 5973368903) (lf 3187075)) (node (node (lf 10404369013426501148690) (lf 9372063005305799114848) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1144019871287689390) (lf 8191093041535610290198) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 1843297) (lf 3375425)) (node (node (lf 123705863954589) (lf 1103512762401538096) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 8191147092427720228900) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599) (lf 3506553)) (node (node (lf 1342104577880981547) (lf 828753600028393480) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912724033677) (lf 8191327243009885143088) (lf 114912724033677) (lf 114912724033677)) (lf 1859795) (lf 1884262)))) (node (node (node (node (lf 872488965) (lf 8412724189696705167388) (lf 872488965) (lf 872488965)) (node (lf 130304007577771) (lf 7453367386077380771848) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 999910180299456586) (lf 14966989007) (lf 14966989007)) (lf 9445854497302812360888)) (node (node (lf 11879456909) (lf 8265096220299510841420) (lf 11879456909) (lf 11879456909)) (node (lf 1573049) (lf 6051252713483388846100) (lf 1573049) (lf 1573049)) (lf 104576584825608357357961290) (lf 3244303)) (node (node (lf 88521223397525) (lf 1103509461182251016) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557105825) (lf 828753601236353050) (lf 106115557105825) (lf 106115557105825)) (lf 1153045214564843680) (lf 3244369)) (node (node (lf 12013854883) (lf 6493884492663606050824) (lf 12013854883) (lf 12013854883)) (node (lf 14564335813) (lf 828759099599880230) (lf 14564335813) (lf 14564335813)) (lf 16040960171) (lf 126454307012636))) (node (node (node (lf 11074183301) (lf 8486457131592242069548) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 6051198665889813790732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206733) (lf 8781560015069509140550) (lf 15101206733) (lf 15101206733)) (lf 1941693)) (node (node (lf 14161191059) (lf 9150566961834990714964) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221098) (lf 7969786154746709934100) (lf 855787295844221098) (lf 855787295844221098)) (lf 6510321749) (lf 3244321)) (node (node (lf 2214846487) (lf 1103489671851704356) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 7969741125347505913888) (lf 13624713411) (lf 13624713411)) (lf 57731139018789) (lf 3244383)) (node (node (lf 125355399856260) (lf 8559955857719852957704) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 8191246172719034187814) (lf 1663051) (lf 1663051)) (lf 1941733) (lf 125357211287616))) (node (node (node (lf 112710479093893) (lf 8412670162993851039802) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 6125012663782550487052) (lf 11745452199) (lf 11745452199)) (lf 12544200349672429731908) (lf 1153061708850118846)) (node (node (lf 954848892909928580) (lf 126458467762266) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341807) (lf 7010456384819777716246) (lf 4228341807) (lf 4228341807)) (lf 140202833862875) (lf 3424565)) (node (node (lf 12819095703) (lf 1103478677137915946) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 6272640672762163413028) (lf 14295802051) (lf 14295802051)) (lf 61029942616163) (lf 3309935)) (node (node (lf 7046750217) (lf 6493974564656153624584) (lf 7046750217) (lf 7046750217)) (node (lf 59928551710789) (lf 936849889374634032) (lf 59928551710789) (lf 59928551710789)) (lf 17114718383) (lf 126458467762266))) (node (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (node (lf 105564995961004) (lf 8191147079233580695564) (lf 105564995961004) (lf 105564995961004)) (lf 5570617367) (lf 3350935)) (node (node (lf 102814874558611) (lf 139653278580836) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019321196232862) (lf 7305703369191469744150) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 53332555735073) (lf 3547567)) (node (node (lf 123708011454621) (lf 134704671424600) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 936849888569327652) (lf 1630279) (lf 1630279)) (lf 9076870068535266394278) (lf 3375485)) (node (node (lf 102815948431523) (lf 7969741112153366380552) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697804) (lf 972881985465417790) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2040053) (lf 94568469331996))))) (node (node (node (node (node (lf 548883) (lf 8265060165114212745244) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 7305703361494888349704) (lf 12550758563) (lf 12550758563)) (node (lf 5436465223) (lf 909834889216999492) (lf 5436465223) (lf 5436465223)) (lf 17114783975)) (node (node (lf 2214731789) (lf 9150593972437638709312) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 909828289194442764) (lf 12550824099) (lf 12550824099)) (lf 8120967257) (lf 3227913)) (node (node (lf 120409073868947) (lf 1103469878763061256) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421881) (lf 999900282413105174) (lf 106115691421881) (lf 106115691421881)) (lf 141302345490649) (lf 3162439)) (node (node (lf 8265006124671624773776) (lf 1103509465208782916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126457663250626) (lf 7969849213937586257956) (lf 126457663250626) (lf 126457663250626)) (lf 1908841) (lf 3539325))) (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 7674755336560062316552) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 999917876880851032) (lf 14966972615) (lf 14966972615)) (lf 1007707)) (node (node (lf 11879587985) (lf 8412697194487219961932) (lf 11879587985) (lf 11879587985)) (node (lf 16644571321) (lf 828752501322055700) (lf 16644571321) (lf 16644571321)) (lf 122610245066907) (lf 3195157)) (node (node (lf 88521223348365) (lf 134702523580428) (lf 88521223348365) (lf 88521223348365)) (node (lf 7121298999747529801888) (lf 8191210137324945391642) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 6913024035) (lf 3391829)) (node (node (lf 1351717) (lf 8559919828922833928200) (lf 1351717) (lf 1351717)) (node (lf 15637979273) (lf 855785095410728998) (lf 15637979273) (lf 15637979273)) (lf 15235375275) (lf 123156845821996))) (node (node (node (lf 145136608681988) (lf 8486529189186280128556) (lf 145136608681988) (lf 145136608681988)) (node (lf 7449485359) (lf 7010429357724455305228) (lf 7449485359) (lf 7449485359)) (node (lf 696403) (lf 8560262142076933308496) (lf 696403) (lf 696403)) (lf 1720444884832075838)) (node (node (lf 14161240211) (lf 125358553464916) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 936849887495585812) (lf 12685107373) (lf 12685107373)) (lf 6241755165) (lf 3457321)) (node (node (lf 6375596059) (lf 1103512761596231716) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 909828290536620064) (lf 15235342531) (lf 15235342531)) (lf 125909316706469) (lf 3514795)) (node (node (lf 843815) (lf 828744803935240200) (lf 843815) (lf 843815)) (node (lf 120410416455883) (lf 8560226090190170095654) (lf 120410416455883) (lf 120410416455883)) (lf 15906480301) (lf 125358016593996))) (node (node (node (lf 918828891648401540) (lf 9371927876426256826426) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583343) (lf 7305631306099873546252) (lf 16040583343) (lf 16040583343)) (lf 117112149942421) (lf 17249067233)) (node (node (lf 10604437650) (lf 125359358771296) (lf 10604437650) (lf 10604437650)) (node (lf 106115691405471) (lf 828750302432985110) (lf 106115691405471) (lf 106115691405471)) (lf 140202699612319) (lf 3522871)) (node (node (lf 53330676293661) (lf 134702523875376) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295867589) (lf 7969741127546529169444) (lf 14295867589) (lf 14295867589)) (lf 61029808136231) (lf 3506547)) (node (node (lf 1333122667527847972) (lf 828752500516749320) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 51132727140365) (lf 8560145030894435418160) (lf 51132727140365) (lf 51132727140365)) (lf 2023669) (lf 1835104)))) (node (node (node (node (lf 1335429) (lf 8265096193911231774748) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 891813890416492552) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 909835988728627270) (lf 6375989323) (lf 6375989323)) (lf 25233924200)) (node (node (lf 3288473609) (lf 9371972915721065496640) (lf 3288473609) (lf 3288473609)) (node (lf 2523156) (lf 5682272796012252938260) (lf 2523156) (lf 2523156)) (lf 136904298930389) (lf 3195149)) (node (node (lf 981886983952621714) (lf 134702523547656) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691389089) (lf 7969849206241004863510) (lf 106115691389089) (lf 106115691389089)) (lf 141302345490593) (lf 3342663)) (node (node (lf 2885984291) (lf 1103509466550960216) (lf 2885984291) (lf 2885984291)) (node (lf 13356277897) (lf 8191291207615796346916) (lf 13356277897) (lf 13356277897)) (lf 8121032805) (lf 3441023))) (node (node (node (lf 9463472261) (lf 8412580083304722071596) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 8560226073697495678984) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502292496) (lf 1071978769453793374) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 893021)) (node (node (lf 1204243) (lf 9150593979034708475980) (lf 1204243) (lf 1204243)) (node (lf 1414197357364863002) (lf 8560027921910960783380) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 122060489244826) (lf 3162395)) (node (node (lf 720662262378037388) (lf 1103472078725873686) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933327044768) (lf 7453223284083444187168) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15369789603) (lf 3227993)) (node (node (lf 827429) (lf 6051198663690790535176) (lf 827429) (lf 827429)) (node (lf 15638143113) (lf 936849888703545382) (lf 15638143113) (lf 15638143113)) (lf 129757540335786) (lf 105565599039546))) (node (node (node (lf 9887797112474236461060) (lf 136350985551916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4228243495) (lf 7674512144379207122956) (lf 4228243495) (lf 4228243495)) (lf 14295916739) (lf 141304358887615)) (node (node (lf 10182981046450943836164) (lf 139652204838996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12684992669) (lf 1071957876316946452) (lf 12684992669) (lf 12684992669)) (lf 8523620447) (lf 3260715)) (node (node (lf 10805829787) (lf 101166210834470) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 1044936279357980704) (lf 1613893) (lf 1613893)) (lf 130307497435301) (lf 3539301)) (node (node (lf 15436464295) (lf 5903651732698609958920) (lf 15436464295) (lf 15436464295)) (node (lf 13893198019) (lf 936849888971980842) (lf 13893198019) (lf 13893198019)) (lf 1648386740299874350) (lf 125358553464916))) (node (node (node (lf 647199) (lf 125356808634426) (lf 647199) (lf 647199)) (node (lf 35737416622125) (lf 6494001588452941152268) (lf 35737416622125) (lf 35737416622125)) (lf 9002984002601856041108) (lf 17248821441)) (node (node (lf 10404224882845128286226) (lf 9371981940512506298464) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 140200551866543) (lf 6493992586751244533782) (lf 140200551866543) (lf 140200551866543)) (lf 9371954918371161129118) (lf 3162431)) (node (node (lf 10625756967207516225552) (lf 1103500667773452336) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14295801989) (lf 828759099465662500) (lf 14295801989) (lf 14295801989)) (lf 131407277777095) (lf 3424633)) (node (node (lf 32438747504683) (lf 8191093033839028895752) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 8191264192615101841456) (lf 114912724082829) (lf 114912724082829)) (lf 2023651) (lf 1867876)))) (node (node (node (node (lf 1597603) (lf 8265123215508996046876) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 1044936277747367944) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 1044943977549987910) (lf 7449862223) (lf 7449862223)) (lf 136905775456441)) (node (node (lf 5436219409) (lf 139650862661696) (lf 5436219409) (lf 5436219409)) (node (lf 20804255782) (lf 6051225691885624573972) (lf 20804255782) (lf 20804255782)) (lf 1794139) (lf 3326221)) (node (node (lf 15944730714125) (lf 1103496267042521096) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744801) (lf 6125039693076896153626) (lf 141300197744801) (lf 141300197744801)) (lf 1153045214564909264) (lf 3342667)) (node (node (lf 12013838499) (lf 5903588682303826657288) (lf 12013838499) (lf 12013838499)) (node (lf 15638143175) (lf 8560289139485441769508) (lf 15638143175) (lf 15638143175)) (lf 16712016101) (lf 102265050841116))) (node (node (node (lf 10000375941) (lf 112161729380396) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 5534689831825006821388) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448525) (lf 8191327250706466537534) (lf 14027448525) (lf 14027448525)) (lf 2105533)) (node (node (lf 10134659219) (lf 8265123246295321624660) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 8560036929110215540756) (lf 105015911276699) (lf 105015911276699)) (lf 6241869909) (lf 3326235)) (node (node (lf 846764701413179532) (lf 1103475378200330276) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5033730115) (lf 828753601639006240) (lf 5033730115) (lf 5033730115)) (lf 1859747) (lf 3440987)) (node (node (lf 94569074278532) (lf 7010429355525432049672) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874094915720) (lf 1071957877524906022) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 7315693613) (lf 112163071557696))) (node (node (node (lf 112710479126669) (lf 8486367067296275890234) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 8781316788803793485836) (lf 11879702695) (lf 11879702695)) (lf 981901281160872082) (lf 140204310257855)) (node (node (lf 954848892909928580) (lf 9150593986731289870426) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244527) (lf 6125012669280108625942) (lf 35738356244527) (lf 35738356244527)) (lf 8523603999) (lf 3309873)) (node (node (lf 10671579287) (lf 1103496269055787046) (lf 10671579287) (lf 10671579287)) (node (lf 11953940565910645915652) (lf 8781587015776552484896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9003074083391570215076) (lf 3211631)) (node (node (lf 7046750245) (lf 7969687068957837836296) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 855785096081817648) (lf 1679437) (lf 1679437)) (lf 16040911055) (lf 139652204838996))) (node (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 8560036924712169029644) (lf 106114751783085) (lf 106114751783085)) (lf 6376071239) (lf 3195139)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019871287689374) (lf 6494001593950499291158) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 53332690018385) (lf 3408193)) (node (node (lf 123708011454623) (lf 134703329247300) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 8560081973902582349860) (lf 125907840311429) (lf 125907840311429)) (lf 135805726941383) (lf 3539321)) (node (node (lf 1342104577880973346) (lf 7010510420318724866056) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 130306155323533) (lf 882809992917844030) (lf 130306155323533) (lf 130306155323533)) (lf 1859763) (lf 139653412798566)))) (node (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 7674728314962298044424) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 1071967774337515594) (lf 16040730831) (lf 16040730831)) (lf 9445854497302812229816)) (node (node (lf 14026940557) (lf 8412670172889455689804) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 6125039689778361270292) (lf 16644571321) (lf 16644571321)) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 88521223397517) (lf 1103512759717183496) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 891813891624452122) (lf 106115288670369) (lf 106115288670369)) (lf 1153045214162190496) (lf 3260753)) (node (node (lf 15235080355) (lf 7231754255613330292744) (lf 15235080355) (lf 15235080355)) (node (lf 15638077637) (lf 7010555472807673069606) (lf 15638077637) (lf 15638077637)) (lf 15906463915) (lf 1277980))) (node (node (node (lf 13221666949) (lf 116559775957036) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 6124985642184786214924) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 8560226107782356140102) (lf 14027432081) (lf 14027432081)) (lf 140753864851644)) (node (node (lf 10403111059) (lf 8412724220483030745172) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844221082) (lf 8560081965106489327636) (lf 855787295844221082) (lf 855787295844221082)) (lf 6510321741) (lf 3277089)) (node (node (lf 4228128799) (lf 1103490771363348516) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8560036935707285307424) (lf 14161584323) (lf 14161584323)) (lf 13134568226422340206628) (lf 3318163)) (node (node (lf 1026915284114751620) (lf 5682272789415183171592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033081294923) (lf 7969903258232626429990) (lf 50033081294923) (lf 50033081294923)) (lf 1941709) (lf 1572928))) (node (node (node (lf 112711552835717) (lf 116560715481146) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 828747003226963980) (lf 12819226795) (lf 12819226795)) (lf 12544200349672429731860) (lf 1153061708849987774)) (node (node (lf 116558702747780) (lf 136354072559706) (lf 116558702747780) (lf 116558702747780)) (node (lf 8523341883) (lf 7969687076654419230742) (lf 8523341883) (lf 8523341883)) (lf 123710025195679) (lf 3473717)) (node (node (lf 14966579351) (lf 1103489672254357546) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 6494001601647080685604) (lf 15369543875) (lf 15369543875)) (lf 61029942616135) (lf 3342703)) (node (node (lf 3288637449) (lf 828750301493461000) (lf 3288637449) (lf 3288637449)) (node (lf 42336231399437) (lf 972878686393663536) (lf 42336231399437) (lf 42336231399437)) (lf 140203773452495) (lf 1785946))) (node (node (node (lf 1695919) (lf 9150539929242110165056) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 8560081960708442816524) (lf 97318457409680) (lf 97318457409680)) (lf 6375923735) (lf 3547567)) (node (node (lf 120407060603027) (lf 136354877866086) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 8191147084731138834454) (lf 1581121) (lf 1581121)) (lf 53332287299617) (lf 3178821)) (node (node (lf 123708011454609) (lf 118759604838488) (lf 123708011454609) (lf 123708011454609)) (node (lf 1468229558850871362) (lf 972878685588357156) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 8781695141208057757862) (lf 3391869)) (node (node (lf 11611234467) (lf 8191102041038283653128) (lf 11611234467) (lf 11611234467)) (node (lf 1062962225558880396) (lf 999903583229689918) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007269) (lf 8412553052910864777244))))))
set_option maxRecDepth 524288 in
private def p30420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x322a2a9c5ff0aa5186e2fe861a88db180423645518bfe15422acc5ff0ab115562ff85548aaf17fc2ab44738c0211ca237c60108dd11ae300846a88e31804238461d8bfa1872310c5fd0c41187e2fe861e9bdb199c31f4deb84ce34da6f4c5c30c7d379e059811301dd379629a80189bc719c431f42698bba09a236ac7610da937861fb85149bbf05440754ddd8b8e08d26dbc1511b6d318e33782cb18c5376e0178c84991f14346474c7782aa31dc16581809bb300dc06a4dd782aa14240c14275848a09d26eac15509e5374e28486f182aa13c2197c73f0de10c9e1978637064d1c5e37987168d5f1de43574dd18476373e04e82829b9b00541bd4dcb82b636ea6e4c2650391371e0a880809b8b005c1bd4dc3832606f26e0c07500f213ca365c6cb03ed1a7e0198cb080e71a7c0394d07805e341a6dfc033190936f6055841b010136ee0558db9883a020268fcd1f00a136de073800d190936d612d82828d571d6c3554699860205a233ac0730cea1a626d9c7070d0519f633e8d9e8e271dec3894db184aa02026d7c0a7030536b604e8dab84ae02026d4c07900fe09fa6d3c4f50865369620e84f29b47007402846a180e61a8439f875d0ba1368603c82829b3f101419c837e8d471a8c0394d9d80ea01ec13f4d9b80f607226ccc6870e39365e34c80729b2b1c642174d93807a03526c8c023008d363e27d84329a1301cc684816e9b1b01ec14146d18e7e1b426c5c0b71b09362627d840918f9361e38c84329b0b057c0734d83816e35fa381c7690e0536060ca82389aff0544073470f8de61c3a6bec30d0505347e68f80729af700e41108d79832a06da34dc69b00e5343e15580731a1e03ba6bbc31f054d31f6039843318fa1a626bac2db10ed35ce151832a9ae3182c1514d6f816e03926b6c085009a011c6b5c6870d2135a615581f09acf12d422584cb093d359626588ea9abf01ec6af4d63814e0c7c6a74d6185b20c0a375c7810dd5357e03a82829abb00c46424d5b806232c26acc09d1a95355e05382829aab1c8c37986969aa71b4439f86949aa3029c6a7c2570505349e04e82271a4d35363b786f89a97089c13f4d4984ae07226a3c60f1a8b18c43b687810efd350e36f86c78ec21b1a6a0c0751a2d34fe05b80e89a7b095c67b4d3b8f1a1cd63c087348edf1dc43b74cdd8d4201ca393c7810e4d1ba61818cdd0dd1192626786489a730b7c1574d138136344a3c4c78b0f12335a353c6a70ef61a1269bc41f010134d621584ee9a67056417e4d1d81323472072c15d01c934360f986cb80e6343436546c98ef21b22698c15d01d534be35e86878ed21a1a669c28d19a60aba696c78b0dd134ae03e82fc9a530a34672860e8d1f1dec3474c678bca18c463387628d031a043244d278072018a692c77b0d95348e0be83309a4304ec08a8073009e347e34c87790d19347601780628cfb1c3c039867d0d451a7634e80729a3701cc1bf869d0e171da43854d1987b61f2a68bc03100911b5e20c80808cf719ec36b4d15807206da689c12719f933fe0398cff0d05344613181c88d6b1d6c35a46b18ef61ac2383c7790e0d343e3588d0d8ef61a6a685c6b902d5342667f86b89a0f02640244d05816e0392681c6bb03831dec35341b98372003c0e04d01817e043a67fc7790d3133f601b806299f701d403b82fc99f3098c67bc193039133d662e860c99e7004400b81b699e3191c340c7890d021df63be863099df028c13f42f7884e13ca17ac2f700f60bd2373c60106ce11aa33fc67f0dcd334e66986e899db06740cf85fa99d717f424885950c3533a6300863e99cf015c2004ccb99961ba2672c76d0db71e0436d46758cea338e38c843099c301fc2784cdf9936006266ec6810de9336e0ca80390375336637a86e38f161b8a66bc6250c9133563c48cd38f161b6264ec28f0dbb18c464e86dc99a3071c14b47658eca1792667c6030cb9333601e81ba8e4b1c94399c78b0e65332e3c5876a999305f428f4cc78bca1cdc3b88764998b1dc436e4cc38bd231aa660c25f041132fe2df83cd07f51d0e280876f0ee21d0a65ec5ff08d532ee332861c99730b6c14b4cb7832e0654161421f832a087c1044cb5884e3232659c2e9057d32c6051804898f30d0c63c4caf816e0352311c66b0c4532b606a8013037932ae16382c2995301d403c84ea994f32643104ca5884e057c27546ef8ef21bba651c66919430b2c31f4c9f80f201f40c14c9d8ee21e0a64dc197033217ea64cc60309d1325e30d8605070d325605081510301324e2158080992302f422b4c8f883a32360aa84ea991719b43114c898c0a1882643c0a102a2060a642c0a100911cee3bc873a831702dc06b4185831601d40c24c838bfa188a640c5fd0c06187a63fc0a7063e0a0a63ec7790e3131ee12d85e298f310841ea45158a2a18fa285c50b0c7d31de0aa8181030613b6337863e87d70cf41f544e989da01f427443eb87d631d620c83d498e718c4181877f0f021bda638c5c70bd631be167863e98db17ac635c2cd0c7d31a624e86310e66319e3c5877c98cb066c104474b8f021d2a631c5c70c7d318621d84430101317e307864718bb1dac62dc78b0f113166063810a98af121c24288c298ab113c228801898a718a416a82ac83a3066c12e81d098a312d431384cb08961272627c1c703cd) (ReplayFast.packedGroup 6 0x13ec5a84b5389ee13fc5a94f4f813a086c0334f4d82b20ae40844f4b814e3d260a980809e8f0c7c13e4f45814e3d0e0aa80809e83095413f4f3f84aa086479ec19504113cee0a9825906260bca3c4c7890ed53ce61ed83d914913cde69d849e9e6b16c42df83d49e670a7430f4f31803a0f6c0274f2f89360f02796c03d01b53cae0a180b501dd3ca612c82f29e4f366421847678e8a1d9a709c02b1c253c9612f80809e4716fc2d546a788b6011c35380ce87ef0fdc2224f21818a043a78fc0411e3b15340de4f1b8082006278cc6670cb53c5e13c82cb0b8e016411c4f158482063c10681f29e2710542af837e9e23055c787c0bf01cd3c360ac82b904be0bca785c2b919813c261168285813a019a13ec28500ee09f2783ccc50df13c1603081369e033c041984f0389062f22780ce3f0a3d3bfe291853e9dfb111c241845e9df71d143c84ef98cda18fa06fc0b90211036606f800d01b13bde1b384729deb17d42a84ef3889a1b9a778c25f05f53bbe226846a9ddb098410f4eeb8856178a774c09f08893b9e04f80669dcb186c2f785528e531ca43b34ee3889a11b2251c4d509453b8622684709dbf19bc28b4edd86e6155a76dc20119553b462428ed108bd3b6629585a89daf05f41954ed5879a12b23a0c7410a013b4e08084ae997b0db465e4ed18e521dd43084ecf86d21002766c76d0c213b2e2ff8de89d93034c2384ec78a5e14b400c4ec5889a12b2761c5f109593b06163863e9d6b12dc75a4d4d9a9a0c120bac17b02ea020275fc4851a893af610085aa9d77080415e4d459a8a184275cc657057d0ac615886ed1d6f1dbc3084eb588921282699c25f057234ca759c4110e8d3ac604d80809d5f00340db4ead8c7a0fea755c03b00c92c9e01e81bc95c32b840a18eaa95c32b8456e814b164d2b860a48145029a2b82755c147028a2c426dcc155015236e2754c11900993a9e2ff81bc9d4b14c42d44db380460dfc6d980469d4700bc0324ea1817e35fa74fc4e101013a760ab80bf02113a6e2e383fe9d33129c62c4e978abe173271bc04d1c6e05aa74acc8b0c46061a749c54d06f60e8c2364e918172053c08e8108995b09240c88cac9d1f022c01483e500a138c62de8e309d1b042408680c709593a0e7418d13024e00dc116822b030a037c30085149d1702ac13f4de58a6e3792744c49709d53a1e20e84f09d0b005405d80bd070e15d62ba85770bf53a0e6898127006e08b406f860106393a0612c82809b1b36340c04e7f868e0d142fd4d0f8496343a365c24b05561b2a73ec259061a39ca73dce7b063b0c9418e863e9cf704ac28a8283050a01fc03084449beb08b46fa4e799a4e089c09882cd050939de69c86b29ceb00746a94e7381560a0a738c11502d139be20487469cdb14340c44e6b8eba39a600980d49ccf0c6431f4e65803a0f94731c0471cc335ac0274e5f8e4610ca72ec01d008d396e2df85ae9cb3176c32d4e5781ca395600680489ca714ac2a8427b84b609ea728c25b04fd393e03d81809c9b093434e4e4b8042011a724c40b0e8d391e0b082f29c8b0aac12586af0d92391400281f69c8b0aac0a280ee9c870c34720c25905050b9e17380809c7f09640b08dba9c7b05847194e3b89fe10ba71cc5c1047537ae0ae8dea9c6f1a3c35d4e2b885638aa71ac427070d38ce1338c929c6314ac2d74e2f9b3210ba716cd2f02d538ae32c8e149c531abc0784e27803a02146564e2587ca013a711c07700ea0bca710c0a50091387e14686db0dee0c0a70ec4ff02d5386e2b783869c3312cc2794e17846208bc31f4311862218fa685c7471a15385613385e29c27116c0674e11996e06da707c16109d5383639f85ce9bff37fc1794e0b89fe1f9a704c33b070d381e15480ee9c0b326c0df4e03811e317a700c033009137fe133865a9bfb158c6fdc33506fd37e628a81889bef106c1c34df587ee019a11bc5c1046908ce11b863d046537ce01c809b045e04ac0314df18b7e18fa6f7c65904ce0bea6cbc01d1ad9363e0b48d538d7a34e634380469a43027c1fa806699a7170411c4cad809a354c0f94ca78c621bec182434186820cfc2fd4c97807208c41fc80669903051c3a34c5f881610c2327c2670c9e0bea3c5c66519011e1e3b387450a011e1605b8d4101cd1a0631286808f07021c6904781812e10c233ec40d0cf91dfe048842e8ef710246c747798c4a317a3b8c5fd192d1da62fe8ca68ecb00f46564763880e0dfa3b0c62919a51d7e3148d388ebb00f40db44a38c4e128a24ec627093919163128644855b18a415644a18c4e128224fc627093d0ac631482b0855f18a415746478c4a191a3adc7710ec91b963b886e48eab1e043b1400b8ed2002a397c7690e5d1aa63b486a88e8f1de46cb46738ef219ca388c7790ea91bf63bc87108df71bf437d46e18dfa1b823a2c7470e891ce63a387388e531d1c394474d8ec21d3233cc78b0cf11d463c587508de71bcc3af47238de61c8a382c6f30e091cfe39f875c8e631d6c39846bf8eb61afa33bc77b0ced1c063bd87008c631e1c31847678f0a18c23b1c77f0c611d4e3c186308bcb1d9c2f246798ec617922ddc7530b75002e33c800a8cef19dc00546738ce6002a6f3c13b1bcd359e3138d668c9318943244ceb8c0a33aa65dc5fd1975188e2fe8622991317f46444c8b8bfa)) (q (ReplayFast.packedGroup 6 0xb2c77c509b8172035284cc6652091425e1b380d508e142560ac82f88e831cd43a05093802a004406d509181960a3a847c43f010142362fe866b0c7d422e153893aa1130b6c3235087819603b409a50858cd2196a841c44b094142063038584a05340a43c7507f851e3354323507d86d23dea83dc157017e042a83cc1a7069e155a392cc510e4a3bf283bcb5d0c254136174904ca0eb18946a34fe18b223f82839c6050af541c636c828ca0df3dfc3b6506d808206f2835c0970ce93b462238ed0a0d300440de50678bce18fa832c14f065911862448460a0c709e411e504d8cd2413277cc5fd1df1418603d81889da30334768505f86d2155a82ec36b080135366a68610a0b70ddc82cc1b50aad2b3e5608acf0c862b2a413c827019a233282bc14f010141561bb8400a0a70b643b0505184aa0a0a827cb5d0c21412e1d4904aa09b1694330504b872215fa824c6030cbd411e05c80dca08b053c0c34ff7832a06f2749c0411d2538de0438e369a1f051468746cb828a1b2a73cc09d1cf13ee60498ff696cb2d947dc4f818b1a3e02821c08d02d53d5620e8f549d2f105474b4e9f82b63a7a742c4291d091e0620587808cfb024433e50058b8240127f4c0b31fd13f8e0138fe29f8f095c7e34eed8c7a3bb27d3c1471f4d0fde04f83f69c4b022c7124f4b84b23d2a754c0251d51128e22584a29ccb022c7324d69849635a23bdc0950ef51da63118768a08306740e6500b880a402a81fc257201113be0ad84eea07b056c1595003813a400a7f5c0251fd540ee12d8c7e9f1317047c4503985b6335a6f7c1611bdd3bf625e8efc9eaf027c7ab4df5813e37d272bc0a31cad368e0428da299670b146594ed98b7a3b62253c15b094d087e12f821e9fb719947ed4e9982b63a62667c665199d319612e8c64a06f04042585035820240ce25785f9058540c6215902f84c20202816c5f3057940ae2468516a0531dbc307502782fa14723a5c63508d617c430f41ad8b1606b42db8efe8d8b095c0e741e983d23bfc3a586c4a04b004c00681bca047064c0e6502187aa38c280fc52b0b7a154a79acf350b55407604f8068a037199c32f5019896e13142618804a02f1fbc3e583510fa540560518282894f031c2534e33813238ca809c4ff08653a8e04c8ea2a02300c40c5500f832a06ea806c44d095d037e0ad80de99eb33d4322500b866e0f641e04fef85fa0bec16282c296c72d8c0ec8feea01315c40e744ef884612a427750078b7e14d41e585a8a00b080411a50038436400601d80629fef04647fb4fff823e01927fec4b7089211727fdc64518bb317430842b38952042a10fc2b3043d3fe60f886d11eb53fde10a804c9feb04ac31f4ff3861a0a727f8c68f00993fbe0ea8b709fd704647f54fed832219da7f5c087009d3fa60128117019d3f9e2a88fe58bea11c27f1c21500a13f8629485509ccf0c847334fdf8dc20a4a7eecfd90c1d150e7b785428f131e243074fdb8c06186a513c13d02dd268e51383df1345117e25b845e9fb31db436d828e941714a42a94a01941628022c1c54d164d15fe2c185ef0afd3f5e09e8b169fab0f342d449cf8b8e018420049ad86720f024cbc1af051926564ca89ad132604544d54995932a265c08b89ce932b046408989949977180c65d4fd38046011c1aa87010d093f462e2863e9b67111c22e4aeb88f62baa5d0c3351b652d8e5b181df174128260e981d514113136380835298871814620c5950c352f360c482cd03052ef66208bcb177a157c5e64c41989a31042b08c42989b158c2b38c4c9f9f0b6c66b83030f271bec3c94a0b83a6282a782c2cf1e093f364ed81db13b92d960ee81e516692afe55f89b303ba2ac24f5cb6503ba27aa7e5c1d903aa2dba517c1d5145d3f260ec8bd89f8f012400781c89f8b17d42fc81a49f87031405d81309f830b1c15f4fbf88d6036a237c011002e31542374fbd8e061c527ddc5731eb13ee65a181d9167d3ede03e807903113ed62eb85310af53ece10e827e9f630fc47d7c33d07a93eb612380890d39129e253810e9f5733b40e44fa9859218fa7d3c49b01e93e960a58cdc9f470d2c2fd4fa1895231e27cfc12101bd1b4e0f986d30de617327cecf6d0b993e6e1bc803d0aad3e661678f97826604dc05c810e9f2b05d428e4aab8f3603343e74a9395562ab423d8a929f270b1431f4f918c0e196a650c66f194137de1db8df707753e3e24886e69f1b054c7924eed8a5638c477685a89f170f341ff4f7b8a523dea7c4c52b03f616aa7c3c63507920ff27c2c2cf0b8e018411c437186be0dc400c4dcd801a37327c1c2db06093e060e38bb49eff1b6c1484f7d998a0a327bdc5930aa13de614585fa8ecf1d9c2814f77887a147a7bac4eb0cc12a6e5508a9b022a29127b9c28f0dc21ddc3084f71891a11aa7b7c74d0dbd3db639f8cdc9ed712342754f69953a045451e4f6785be1de25b6c6dd05192d763b686db05192bb65b68aed052a2d7222fc44908bd2a465478a37022a2a427b2c45f1ec70a3c370872a9ec33d8430747558c521d527b0c67f0eed35ae00e80471ad6368a3adc75b0f1d1ca6394845c9ebf095c7ac4f5d8076019a0d1c1a1034617ea7adc24119b93d660c981ca9eaf3b9c16780649eab13c47a9c07508893d460558444988b103c3a34b5383ca2ed25a8cb53188a) (ReplayFast.packedGroup 6 0x1ce4113825b02ea04dc09980cb01da0a4436c87330946240a39cc6130942170429582010b5e16ac21283d5067a155c2ff83490aa20b3c846863f0cce069c2e4823900aa1ce4289878d08e2032c090829105821b641698c5b0c8e240a3c6c8df1146240c2e487b9010203e4160813105a6032c3c686468f73172413382c101da3cda39cc5c908d61ce445182c101da237c79b89028c270b9c29585c1040216bc2d582cf00c2416c7c283cb0476096c0d98283014e006407e8132894314ac2e082010b5616bc21282cf0bfe0f5419e8551094218fc33386130b2631ea367d0290c89184e100852b0b8216ac17385ff0b5e10941ea8349067a154416784a10c7e155c305829f034e0ef4105823900aa1b3c23586128d9f161c24090768c27199c27a85870b921b3c39c82c101da03e4040823f0c1e1db43b5873518b63ad430987b921121f5a309c2a917be2f4430981f50f231b2435c47398b263852367c4f50f9a0aa40888bdf17a209040fa86cf0d6a1afc309864f027203e40798b228c2704441608bfd023e2d2c1808093027e05b2250c5c10a5608042d785ab084a0f5419e855705ce15442c381a7069231e41de82cf0e7201dc02a823904d63d4480a80a7094217541d984810c261db436d87350f22227423880cb0521227644e88d491bb19542fd48d5826603b484147918c261dcc3638c4f11b9128630585ff09411ce630582e70a56170410085ab0b5e109416785ff08de12863388ec088df177404082f122c90b9e29585c1040216ac8b4846f0bfe458c100852b0b8216bc2d5842522be0b3c1de85c905ce459c17282c101da427445788df0896128439c879121de240a237c2010a5617042d785ab084a457c8b0905b0796441a173c46f040214ac2e085af0b5610948af91610bf20b3c1de85ff07aa0cf42a882e5058203e40408277047204842388201059e17048af916705ca0b042c3860d0eda1cd407691630b922274841860d0eda1cd446a88e1099e33d2172c2e505cd45a68af82cf020240cc71e82c088df11bc2ff916318ad459e2ee82e90102459607c82c0a2c717046505161859e32ac15e80f905ca02028afc2cf00aa09e411c446f890214ac2e082010b5616bc21282cf0bfe18fc23785f9197911be1678cab057a040418a8f8504720f540908fb108dd1ee624287b88f9b12143e6515d84b619728adc4270771456624287d28a87150c14650a78772429c0245157820212ca8aac5f108d5454e03b807505f5440e33782c92205454612c82fa9eef0b6c1814f338cd6124c7994c418c0a19ac2498c409e6f13542258f370c8922a633584931eed228e45484b70972228a454c8bd098622a28a7c2c905e203e415f514d89264402881c17d220543fe17790ff0579110622084390101452e1b0847098bb025433a464998ba19228a4cd55085d3fe61208ff8a28f12148275145a1e6020289fc8d5096e230a824c665209244fc2754d6780ba04da470cd6711c1335681c8cd50519450e25e883e917712f445d5141897a12d445c513f8cca333c2159048a27b108c275508f886e423a880c603220139fe73f8386a27704c40999139806e036a89bc2651f5544d62a88041036d44ce2cb8fda9eeb01fc1308f74a26310ac2754f758cd23dd2897c0c301d144b6303865ca25702a40c4807d0889312e0078c4aa2530a7465d5127916e449601d8134a2470dc42a8510da21a12ca778c2c31de20afa45dc4b511753dfe009801708ad1e367bf878ca24317c425950f5802e43d288fc07909e1447626188aca23712fc450477d8efa316c32250d18c6a156244ed0d111391d0e3a18610916f04c409a809b00cd227644e84bf096a226a44ec89d097222da88cc3630aad41562e1805d20a9445e25e84b711ad4456139830288c312f42304c4b8026036a5accc4716b213ec62550f58026115c87a5113a20e0af2888c4b51179443e0548ce6a21b108c278510b88d618d477a5109857e441e143828900314416174832aa2070ba46b947c3897e12d43e151018cca3cca87fc2610cb943f631a865ca1f701fc27550f9819e340c0b550f78cd20ba432f50f58bfe0a1c29785fa8e83132c3a08c508b23164431050f382f20cb2878c5f108c6186a877c4d50c8941f62e1907ca1db133c2438cf4a1d742ac2ab50e9993606da850c44b2141431e0d5828c8e53189c39450bf8cca42fa826c2c5209a19a486350e781961204872d06f0c253dbe7b78efea1c7112c24e48afa1c612e425a88aea1c7235c25f88a8a1c314cc2fd50df975e076450850dd8bee0af286dd0db097e130440450db9156131c40e50d9889a435e020803d08e1435616d8e1e835b1d340d650d3896e130c453470d8e7e1c32394c4490e51434625b84c3097a2292867c0110091433604d8062a197179c2f4857aa19311fc5294fc781463f1a863c2e9205943162678644a187041417884af0be2197a77ecf631df9430625585faa1770b2408090baa17f180c32d503583620a327efc2c920693e8e1a48fa28c633f7c31850bd858a3be285dc4af217317ac31f50b78be212ba85ac489216703347b950b180720192857c26b046942b606690a2a157069c14650a9835e3bfa853c3b1006a0ee2816d02d0cbd429615e81590215428e837861099cb339430950a189aa127277dcefb0a01427e03e82faa13b))) (q (q (ReplayFast.packedGroup 6 0x5ba231c463091a11b2231c165010e475408c81150222012c33782ff09ea118c228851b1d3226ac00e80470d121afc513816f152204e407351dd82ca19bc8ec51db82be03aa8dbc04100320d948db51d9891a147a814c0b120511ee600b80150f7140a609e8119004a40a40b751d582ca19bc8ea51d78742147a8eac3a1074a147a8e9c7050d2d474601981bd036e17142a84e1d812a38728e7c19b04ba07228e6ccf7006601dc02451cb839e01ec07551c98146353a8e3c03101b547160508188a38710841a18386a383096c6d08c7a8e1b1c342e651bf882e102c28051958b7a46528dec4dd095d46ee13281ce837f01046e281bea373101421851b7808206fa324c4870c911d6e3ad8cd6a36b108c1ea51b38b7e3be28d8cc5508d546be1e984aca35b010470f4ee987de3ba26d9c4851b6618428d5c49b163946a62b38561182d469e2df8fa8a34b053c05486d6a347053c0844ced99da073273bc01f0166044c0468e7701e146861c380170399467e059813b01e1398e1ef8e62a33b13e40a090428d4f02fc81e4317803e1a9a185c317061618fa8cdc3352333116c1a95197813e10641f7806500220f528cac52b0b55463e8c786f6a3272ec414a8bfc9da714c475e4eb98be617c40808ed305923ae28c8cc130ac62ec2601cc030ace2fe28c7c6eb055d46361e684b2a3171704651504d8be241342564d8f811a363a8c4c9f50ace283a8c3c2d5052d36ce3b687271b653aee1638ebaa30b3af410090dc9d7b170475e4f7b86da3dea7dcc0251f71441633491049d37018474d50278cde409a82dc5c720b53b762e18edc9c6705847195005858e40127f1c0891fc53e2e2df8f8a9d53021c75451358b8a44d2433c62510cd39ee04f8e7aa30700cc66f518184f209dc040517f89721d4a8b6c66722d945f6246851a8bc3181c2f0865ca2f70334147517989c614728bbc0a91a6d45d60bf916ea2e70f1c256517184b63d128b7c2ed05d602028b6c4dd0a3944161629104899b133466b506380aa418a2c2c5ab18ca16128b5cf3704fd45a62f885f30191459e04c8066a2cb14b41b285508e5312dc3945161859a05f409b42f982c20be28afc44d08a2043a89ac52f0366154a88ac07720c142260a7810e913304dc09980b91e5921e643c8898a1072e9c0ea8a0ca067006407e91089de3054c77850299a06033a80ac3730801313e0d58c4e841b08341814741896a1d02433c6270c52219a7e5c64316f13f0e31b8136981b2fdc605864318193e660b082be8e6703fc3994f3784aa096c2d54b4b8a56154c5a58f0780821542712c0291c493b062fb819722693abe0ac810e97db004c7574bbf977e28a40ec8bec9c3f0cf400c4b5789f2190c27b8b569bc70d241ea446f8a5611ba46bc4d5099e235a6baca1317be07645d84d2184c6072a07bc0f702620544064487985aa21e267ac2d90609313e88a8f0705192f9e5fe8c270c8630aa45ec44b088e22f25e8c0fb095d216616d88589773007c02347cd8f9a279c7e58b60969714ac2d78d790aa5238601d8d208f9b23843e6446f88de16aa50dcbe7143607645dc4b2384ca072a42cc2df10b1280e5d88b7f03aa284a481cb0717660a545ff48e183be074c4fa48df942e2f8c0ec8bb491ab2c246008295176922be62a801901a211b2451c06107f922765fe8bdf06022d2a3dac2d50f691f6626784d50fb11f8626587e08f9b2e747e58a028f730a2c1a0478d807e036a322c0fb09651866372878e8c2702ec05e85fa894719145ce81dd140512860e38cb888df1704295846f0aa606cc2a880410b5e0cf42508425059e17fc25186130c7e19c430c852b0bfe18142ec85fb003202ec7e180c5026a12bc0aa8eb08c3312842e0852b0b5e11bc2a88553008206cc251833d0c2610942f1807b003203fc30c44a3867a109416783d51f623e1412d8283014e006478280b9026511be2e084a30942170416785ff0a9a11bc7f08de288df14ac2e085af084a178c0da81b3094214ac2e085af084a172403d846f07a6006407f84550c3313c4257446f8b0e165c237456d8c323022237c1a71a52240c47888df099a11bc14644a18a5617042d782e7094615b4250473980aa04ca399c455095d15b60308f85079a096c141807502f63e62251c2cf047608d402a8db489430b9c2ff85c1059e18fc846852b0b5e10940d381b3036a12842a8833d07aa184c251873306da15b2399c90321aa22522b6c56d1c3e0b546ba456da28e21f2251c2cf0b8209ac11c80550a5616bc21282e7211a17fc31f81b3036a12842a8833d07aa0a7c25185d9039201242b6864583b607944fa456d976a076450b44a189420f4c2b6861388aa00622b6c3d3084a14ac2ff84a30bb215b42fd828b02ea3f0a251c01901fe12bc28786091f8617ea250c4250a5617fc1ea801506920a2c2fd856d0c1111be36c86e118b61ddc322860f12050b9e167852b0b8208042d582e708de04048198def058111be25185ff0a56170410085ab0b5e109430983d5067a155c25083bd059e1ce423780550472029c0d3863f026604dc33280ed019622bc46f82910db21ccc841473989460b9c2ff852b0b8208042d585af084a184c1ea833d0aa20b3c31f85970ce1128e2ff852b0b8208042d585af084a184c1ea833d0aae069c25083bd059e423431f866711be) (ReplayFast.packedGroup 6 0x1e563d280cd0f292b469178ad107be293a917c3e507b22932497c941125e11ec49f522d866a3c4a6e1c5ff1b85404e2039012a45712544be5229801e01924c8c127244926264c889890ace2562913c04106f535ae0428d6aa11717f48455225806e0372911cfed0d09479e01d85ff0c02479a910c3d923e247ce38d87130785479e19e91e6a3e30f648dc4dc58bfe18040078dc4a3db02448f848e98bfe17f48f991ed090a06bc47451f38bfe17f43008483090e47ca4c5c429070d256e4ad85610ac6262a4adc95b0abe254a7e6cd5508613da62fe82a7121d29fe2fe829f130529be4f38b83176a075450b49e794de07740eb89e694df2d840f189f4939732ac0ac82bc933b272c537899d03b6266a537c1dd03ca29ba4e5ca7f1396269a46fc4a311bd2d965b28fcd13c12d7e4f98abf965207744ec49f383c6075c4ed49e5957e27944de81d9156d27c6062810893cb3da40ed89b093c727c44f98b5f13c627c44f98b5f13c927ce4f881e103c6075c4f949e383b6278a90fc03f243b02dc06d503987121542665c6111996314a3c9c7932071486e2be89cc9ed307740f28ab098df171c6374b158be617dc2bd4a979ed22a5a54eca61162a045c54e4b5f83ba07940f18b5e893f112c24f4a63822e298a90cc6b70e2e0f1290bc11502d54856385837ea4271c3c54f5211858a0b028b8c6070a6245c2907c4911ded48362c781af20de183a905c017002a0a2a904c5c30aa13f961b98fe51db9438630390e0a40f163c8b35145859e4512083c52b002a08041448ebd1c6232ac212810707a941662e2837920b1481610082c7200a08ec901c09d00c9480629781b31db947be2ff91eea3ff0f241fd51fd884a38528fdc3c90b5147e60c9906d076947de2548c8ca3eb0244047896ca3e706bc46451f1808e397e72f868a908706bc0d58842a3df089c0dc4171808e34bc0b851ed8bfe18040d788bea28b46048a251eb82fa146a8f4c7070dfd479e1f8837aa3cb0fd475551e3814e08f23f8c0911b2106c60d887f0a337231c2c488ca8fc300ac8cd47d98fb21f843f551e18b8214c42d551df8a6217542d550af85aa314c18181ed215d31ce3148c72a3bb180463751d98c26006261cc2e9065115b62b68c38a3ab07f465551718baa15ea7d5c2631f55459e0d78d28a1f317142a950c18142060a814c37308d53fa621591709f330f3481b4f6185be2e962c68f6119a12dde21584231d492dae0ad8f989403181c2ea857c93e32dac50089f096d72dac0ec81d516ed2dae5b581df17493ef627d816c9ceb023c12080729adf18f40994d09802e003c1649112995f04640128087009a16e47f54be3816204f487c4b27866e0f0c7de8354963300bc8b34ae380723b9a415c1af10552b7e01f846a95bb0b7c1564a5da1820b0a512c5c104020b0415e85f7018a40f42d74a2394ba288c5124adb8b86156256cc0b9017a12ba52ec1191449224e08c811314b9215e44982df10ad2a7e09f80950d451ba662982d50dd12a6654c8b8317c6074c5da4a99953207840eb8b9c95332dbc0ed8b6094cb19a48b7865e8f271e4c7c14a5f8a2e02a428d4a338cd6123c30d4a29947e2a6408a8a9e944b29940898a5e9447045c58c49cd939a27462c6858f11ed273647d858b11fd272e0ec8a76865f007402640df95b20bfc27a80df010e05c435e868713a20594337832f08d2147c8ea804b06da0e7c1c48e5d08b213d417f81710d7a1cbc4e681650d7219bc28d851f0f3e27240ad87ef18c208fc4e5858f0915272e4e58a23145204f42068746939b2734519847b14492b663378165065e11a428d851f07d6037c02584a913921e7a547c61301a9289e64d8b2693ab02d407849d38bb2080c2d549d18cde059419784691b16146a4e4c2cd026526fe0d182088efb108c2548fae8d83056415c8e8c865f021c8ea80df009645843be845909ea0bfc81489c902ca19bc0b886bd0d523fa4246851f0a360cbc36089be939313d417f808701be39d40b8477d82ca19bc3be91d89377125c4dcc4231f5d1df633791d501be012c8b081650efa00748be82ff1352059433785050d820cbc547813b1b1d26a609e8d8e8efb05948be85050d821df41c489b88efb26ec23d89a88d8314140af846d08a2039a231c1a319810cbe28d8e9908d9046e1228d0881c304fc56e40df944e18f48ee866f02ca118c08a91d501c2037c1968d6f023626fc56c839f03ca2b8a08dc463007e044484d40df89ea021c8ea8463007e11a407091dd144e18f42d9866f02ca146c08d811502220d741c480df1cba1a2484d82ff0d7e05bc09f832f061a2b7a197cd8b15b5037e06f909b13a9037e33781650a3613d406f830d2136274206fc2ff0d820cbc06f8caf137d0cbe154832f02b64422360c9d3139202fc06a432f827e05bc36086bf065e1df411f8dba8efb132403982e3082a18943be40e1a3ba118c234803f0222475417f84f5213603824ebc24f0e8d038609e80e1022a021c4eb816f0d7a1a1c72e847b07122752513d1dd0cde059423184690a3600fc08a8111010e475417f84f50c023e4c06f863f071247844eb91df144e1af43438e5d08f627528f0c111195d477e17f81150222021c4df8e5d0d121afc0b7813f15b60c1c56fccaf15b92a4619c840d06fd275e04389d715be007409e89ab9aa6)) (q (ReplayFast.packedGroup 6 0x156c5d05291880e3fbc2d28e2b1482291c09f824b25154a3e7f7842d149a2b44202842ea51b10a40ae928784b6497a6bec0a31af934de12d8d369e8f076c1d68a549ac70cd420a855b06fe1c3c34580231bf228ec6b18a3f1e8e49ee9198a429ac7008c19a84150ab60dfc387868b1ac6290c04780469ac7008c6fc8d63147537e60468046844b08a41128df89e8f17245228c7f1e8e09548f052138ace484a93cc24d03e538be2ad8e2f24271b1451f4e2f82ba159c52b842b1bfb096c040419d82ba08fc123925f148505769098a4f033a28fc0ae840914a6057c0b0928482bb49e4523815d02c228dc5298dfd08f229426fece2f132637f41cc8a4aa4f3484c5278fef250e28ec0ce8a3f0272093c03986bf24f228dc0af8a5309f605bc03a807b05fe0c041418a429c5f067451f8e2f24f54a26391877a9c5f4a1c51d9213149e3fbc6fe8a4b033a28fc9448a57071a2924946824f0492291c52081610b4a294c6c88ad109f638ba946cdfd14960e345249213149e3fbc09c928b8d3a1a1c6c85289a426293c7f78dfd1496067451f813904a21a743438d91071a2922943c19d147e05440a99285a4d228da7f7c091012a3fba93dc1dd14a937f69098a4f033a28fc09c840724f628dc0ae815f02a2291c5298a3b049e025434e870b1bfa264c23b8a51038e0dfc0ee833514aa0e8c5245281808e000c1bf4dfda426293c203927b146e04e40ce8a3f02a228ec04a815d148e093c34e870b02be294c6fe847714a149ee0ce8a3f08fe294c0b09269852a291a6fec3af074a29546fe8a48a427067451f9269132649ec52a921324f629540ce927f83b628fa93dd269075a264a934d26914aa49ec523815d02c228dc529839308fe292a93dd26914aa067451f813900f6093c93c8a3702be05445298a3b011a49fc5219281250a1ae493d528582721d1c20992838726292a940c2ff1ce549fe0ce927d83b228fa93dc16f09f20ea45285279833a49de14a8a3ea4d708647455269833a077451f524d8a6216942be50e18126023c7f7ca3b0ba2264a0cec07b0392003c03a80490339366e20a8a56833b264c03a807b0392064c51e81df14860a0c4c98a4503be290c18f830d033a28ea33ec34508e106760ce8a5513260234523813900f633dc8e781cf147a29042b985711496295c20a92590d0e392a0cec19d132519de10c827e833b366c0f181931479038e0c98a3d146e49dc131847f14a605840c6855b124201149268677033a29340718a4f0156077c521419d80f2066c0ce826302c214cc00b867d21c237042548fee8cfb129479a4677947a28dc23f8a53031a003c040841d0846293c52680e30092264a071c3390042367c33e870901c619da926c193147a49a42bc926b249a292a934c19b1482064c51e80171316292c23f847b14a629442158e3d0cb205849348dd31e3602b293bc19b1482064c51e8017049a295c93a8e3d14a611fc5258579131549d61268a570482290c9359268a4e749cc5218d3d03c628f2939c24124e3473c520526f9a7a28f2925c0a71b8d4916202833707853f1e0168335080e1c74385847b06fe28dc23b855b14a607440af8a41031e002c05780e68ba349142e88a551b7e28f40f08fc71485491651f85d114aa492c909d21314853d6e0ed8a548ba30e6c9228a4a84bb156c9368a4f04ba290412b8a4304ca295c11f8f5b0e8e1cfc35c85d100fe01ec320864314a613c427a850d14760c040b7526d84ae290c1328a57047e025c2058f9ca4d715c452a807900ea01dc935899324be4942935c57103c62952934c0ab149e49a4051899303aa28fc03b926d149649ac0e5526d814e28ec0518993027a020c23f8e4b14a61a0c343874724b209345238e2b14ad49ae00b8079070d49a62028407149a470c52552678816293a70cc1610cb2169470c52658146290c1cd8a5503b6078451f926399f228f2930c395149d497e0518080a4bb0444084525b827e09143a3525984961a7278dc41f0cb21414278434186823c6a917c14b028e48ba92bc0a103be264a71cc19b03260b1c71c5255861a2912929ca3d24a30784521524f8146290c1cd81e114a9493671e90c8a49736fc0e98a3ca493355c923c31f148949161d78a5108f636dc51b5243875e2942920c097086548fe1d78a54a47b04fc0a48145147628dc7508a38a47733dc51e46d3849a1b4a917d22f146d48ce0ed81d303b2295451e899324660eb452752338ace105404b8e9714aa07644c983af1b7e294451d90130e3a1c2c1bf8339246611dc5268a530272059409e813b146e48e651c80bf09521a9c0879237859204da91ac0e7146d48ce19c8a4d066a29241998e9714aa091c04b84070d46337433a87230de61b441eb85cd0b9e156c2b38a3f2466294c4dc84a51d2628f478a81d1148148ce04b843309ee190c5288a47074a098c4c98f592463077c51e4e97848e025c20381e503b607844c98a3f147a36fc67c8a3b148e04fc35186f31d2d48be7888a389caf395c52a921383ae1a7c51e4e578736292c1d38a4904a2159c20a83351b6e28ec72b8a47075a0dfc9098a4e9537089c4704a23859e015409b488f89fe13dc598487594462a6a42bc85705aa21d2438c88f05aa21c242ac2db05be215243cc2db10ad1ed63da87c090b3216443c485385be214a4e5c2c71395) (ReplayFast.packedGroup 6 0x293c2e88a3b084e294c27d88ed073214621a3d23914aa01c491f8a4303b6078451f8a3d0066064c00c833b068e474291fc15d0146497c6d58259147e395c9425239a4720e6c5255239a43228dc23d9242a3ef1094943518b947605740a0813b2472294a51cc109147137ee2038dfaa077174451d84070856294c27d9240a013078451e4fa7884e3e9c1c34fed9fde098c1328a4714ae052492e4fa79fde0ccc19d8343149229347a3c405244137be8119233147d36f629585569a6f290409f92588e7f34dc05289930e7e290c52a927d00ee402269bc73f1486107c0ae8d37147e07647a389929a6f0994040473f94aa1cfc2b88a3f075a264c1cf8a490046291481d8a3b011a37e47f68c4583aa28f239fc25b0156107c4908c7b1ce6462c13f4717a48e28ea350c5c1047913be0a08c4484bb02ac69b40f582ba03d412d8dba81eb264c52181d9147e264c07a81f199ee48c207ac26504ce49a451f4071924200543508a4b01ea28e406280c700e2100c20a8413081a101c52b8a53149a293c25483d50b4217ec329843d09dd01c638b8a5300e23fbc8708def149e290c03f929c80e31a845259219146e11ec528825d147e1c5c52980f5147201c409e81491476291c2e88509132607c40ec8a431e8a0c4c7db41f18a1201dc03f8dd3191a0bac07f904480e3097451f86a1149636f4523807104b2099c521923314ad01c690c8a3704ba28fc5228dbd148e1a84525847b14a203d451c807102ba1a6c69281c50e7e290c1868f0d05e6290415481f1041609f239fc1d903b61cfa6ded219146e49dc12ecfa71b7a095c52190e1243228dc1318a4702920972864c42323ed37be0ae80831fde020420e8a4e8e7f48fc4c940f58e7e295c90c8a370d42292c07a842b21911c5e3508a4b243211fc51b40f58d42292c90c8a3702ba03b439f8a5724c203d451f8295148e29148648015001a19646f782fd060e441c38b82c2a4c31cfc52b80f5147e486451b826724d11cfe07a8a3f0d42292c93d873f01ea28fc90c8a3704b249a239fc6a11496486451b815d0e7e020c7f78081149e1074864473f8d42292c07a8a3f24f6486451b80f5147e291414a8a470d42292c20a814300e2337439f856702ba0c3417d86410ba503d607a8dbd8026073207ac0131a2203d22b5c6591b8103d65238dbd14aa15c42b586a11496295c20a9219146e050c03880af002a004c94c8a4321c207248e7869b00fe290435882ab01ea125c79a4dbda4321a8407685871b7a09947d34dbda2d22c542bd85f501911a869308993243228dc9328a3f052a291c350814b027a294c51d84271e9649b2350d219146e499451f8a45052a291c930899324ce4a6c2ad807102ba4a7c9518a431b7a0c3452782fb1fde19040ee8a550ade1a8452b52a3a4c24a860ec8992a53f0964936c1d91485499693089932536004c2b98d4914aa07945215261a536156c90c8a370026174451d813d24ca49845235265a53605741c2839b24ca2954040825904c649fc5215267a4da499c523526da53e264c037929b0ab6486451b801324c30a5451f81c924da4982933d29f1326100c0ae92650102099c52b839524cd4a7e201929b243228dc009815d253e01dc9508a5503ca07745218dab147d4a862b9856f147e295c14a81d90816291c5218e7d149d4a7e0ae81c9147e07740ec8a55148615bc9488a56a53b486451b815d25394a6e00a929b070d4a7671f80ab148e36ac93b529b8836293c7f79219146e100c2138a53029601c43a3868308f229441c58399149236444c9529984ae3e9a73ece7d14894a5e0ae81db03ba290c92f8992a52b194c2fd521982ba03aa038c23f002607240384fa780260722038ca3f049229041278a47252a0ae490c825114ae05740388a530e2f196470c845509e501c651f82491482094452b85a5149a093c5239295057228e415482431486057411f921924be264c7a58a3b00e202bc24d8fa70d661adc3438717078a000c6fc5295947e090c521815d047e48641278a47010209245208013198209e41795219947e093c523823f02ba4a5417e825114ae1094526842914960ce42158a53049229041278a4700e202bc15482b91472126c90c8fa6a52b09442ed8a56a51f196c945c5ef0b5147ce2048fef25152b46205842d149a2b44947833723e54a4e00b83872386262c5268a57252628fc0cd819f0b614a4e2138a5308063fbc128929314aa07744c985d1147636260a08d88a5270e5c1cd838d14a2264c5248f3909ee0cdc8f9877ea523102c20a8a4f1b7a292a935cfef008d497620582530d3949263418747247b48f45234fed8d061c1c3428e7d07260e7c5238a4b1492093c19a9249148206447f680af24ba096c52b84150ace0dfa92ed249148239f452386890d7e1a0c364815d1ce63a2c63f82ff041628ec0f88d69027e0aa451c925d02d1492612a926a9f8f292c924855b0abe159c52a8a3f075e3d7c5288a3d1f8e1dea924ca4b066a101c1bf870b0e3a1dea909ca4914960cd42038fef02ba108c9248a57252228ec90980a324be36ac6d88259147e29045238567027e485492c5213a492295c5258a4913264a4c2ad9212a527101c7f78ba0a52310b40ae85d1014e0ecc2849247031149265258a4904b64a449248a3aa5230574211825b24be264c2038fef2522)))) (q (q (q (ReplayFast.packedGroup 6 0x38e16480e281eb027410d8f4081c70174819404382ba28fc90c8a3701c6010c07a8d3d147a49d493840f582ba28fc0ce899301ea038c0218a43015a091c52b92730e7d07c67a68a231e15057652280e3049e291c1218ff3148503d602180a71486038c1228a47048628fc92b926281c703d4521819d1326076451f80f51486038c0ce899303e248c207ac0e301ea292c021807900ee05740559291149e295c2028225149a28fc1a192971c362952112c0f5149610242058a5314ae15e47d340f5a43228dc0ce8407082a104c5278a5701ea294a0f8c193008601dc0ce8993039607c452181e514aa3eec2b88d9b149507c6021807702ba02ac9488a4f14ae101c2bc8a4a81c707c41128a3f2432010c03b819d132607240e78cf9147a078c52a857301c6292a112d219146e010c041807900ee06744c981d9252e290c52a80ab014e293c51d813d0e8e1a74341870b1b2208945248003038e1d8c1c68a4a844b010c041819d008e264a0f8d219146e291c93b81f11486291c0ce89931a7a28f40108043243228dc0558a4f0292020c8e78a4124b21a1c93541f1a43228dc5239277008601dc0f840718a124322021c04300e228fc0ce92a080e306744c98043044a08fc33b8a4f03ca29543518a4b04aa01c2351c5731afa3e9c5294071949206744c98043044a077c51e8677149e0cd4811807102ba156c3b180e70e163fb451b4677844a099452b8043033a264c0ef8a3d03ca29545228393073e292c5248d631bdd0d1e28690c884ab06744c981df147a064c78f422987ae0f0a112c04303e306740f889928087290c1a38a55044a010c51f85730d89010e1148a4f14860574384804308161c5a021c7091486057438b8a430086095452082490452293c7f7892119ba1b4435186f3032219dc12c85d303ee0b7c5234921948a290c721923c8e1309545208191049208a45278fef1486089403f8403084e10a45298a57245e19de66e86d11d2d09560ce899303aa4382114ca43068e29541c9822580860d1c52a8a4b04521cfc52b8225073e292419a819d13260e7c5248023082a0dfc387868b0e11089633b8a4b068e2954114839f14920cd439f8a57082a010c0ce899306fe1c2c73e82250506291c51d8255011a34da112c229033a264c0ae892103aa09f41128a3c8cef353c51f4229949e08a4038815d1b5628fc33b828304b2291c14a92348cef08a40ae8dab147e292c33b87179bfa295a33bc407033a264c7f7804304a2075451e8a45063e0c3451d8a47027e19dc520924924b21c2c94045d1a39e34f411d422980fe09fc201807f033a264c038815d0416174431e8283043a08a45208a3d031e075451f8a4518fe0c3451d8137148e023409f824b19ba35243688e391ad228e22e8c07f050624847338a448087174451f80431b6a295c2b38a4b068e29540218db514ae0e4c1cb838d149229442ad91c3149e057456884f509fe062451d40438ba228fc1a38a55033a264c0218e5104fe295c11f82590ace292c1c68a4900460d1c52a819d13260e4c5278fef08164924384cdf90e2d010e2e88a3f0ab60d1c52a815d04ee1c245278c451496010c52082491afa294c21380809afb0e34524819d132648bc8f94043868e29541c6819d00e2057410c8db100860e049498018988b0d1c2e88a3f0e12293c105819d1326101c7178d7d148208646224d7d94a63fbc124819124aa291c0a68d0c8e13295439f8a570ace4a0a2e8c55b0d890d1e0ce899303ba078c9378a3e833b17442ad8709033a462c521419d8e12067452b923914aa05746be8a4f083e0d1a6bec7090ba2156c6be8a4b033a295c0ae84071eb6099404084252076293438e833924291c2691c8a5500ee028c5218709147e078491d4709a4723ce452a45d1a47229543848a3f0ba23ce603b8079252d17466be8a4b247229543848a3f0ac6067452b85d1147605747ad8f3914853d6e51f92391eb5462e6be8a4b033a295c2e88a3b02ba3ce612e825b23ee293c0408a4d1fde101c215833914a60dfc27d870b0e3a10bc79c9009806a01226bed23914aa067452b928d148640248c5923914aa067452b928d148635f403b8f5924fd462e91c8a55033a295c9468a430af249fa72bc0331af135f60ce8a57251a290c214923914aa05741a3c08104ca49fa0ced23914aa01c40ce85610abe28fc5258395149e3fbc2058347147a00cc0c9801906660cec1a18a49244229321a3d23914aa06742af8a4b249e48e452a819d0abe292c1ca8a4f0ac228fc2e88a3b02ba0e3c1cc8a4914a213fc56884211b5649420cec3471496067451f92331486395c5228a37052a291c12c8d7ca1c3290c51e867784aa19da0cec19d0e1348e452a86c52046494a0cec3471496105491c819d149e0e84524833506fe1c2c2e485d1147601c40ae857f0e12039c51b8d3d239e33e409e8a431482291c87092588e13172491c83470afe473c3844fc7848e1a72384d23914aa067452783a1147a0d1c525841514920cd41bf87091a4a02945209253031e095c74bc27f041649e20cec19d14a20d1c525923914aa3a5c5218fef0ba228ec1d28a491bf63f1c3858a530e3a484c91f419d868e292c7f784150ba228ec809871d0e461c2c1bf833908ee11ec5268a53146e462c211819d0d4548fe8f88a4c868f0d1c1c283470836) (ReplayFast.packedGroup 6 0x1244885861a8aab165c86885970c3617bc2aa4cbd8be2124465e526b8a5e064c2a94ba585aa2e9254ec3db1b452a5e6168c1708fe2c2252dca5b152d29e62f585ed0191296e54e81190226296a044c0891512025c53c40898112022c5ee4b5b96b613fc624526985e6421417e51e987ca00a419a8dfb23d20d52252c4a50846378a933c485119d225e4288273112d499616382bca4c709cc4274d55880a0f6c2178d5500a1346e62a8470986f0cd468d4beb88f611e45f54c33986e11fc23c8c32986f30d423d8c36a4c349445ef4d1b882a346a405c80b09d50d5e22d802b06ad362604a8d88a4bb199c2f052578bf6495622a84530031494e2e38a3e901713cc333865c9007200c40590191d7d49465ec924f88f62bea61ec4070816101461e5249881610ca923c0330379448e2cb9122a48b147c0aa8516a48714ac829d0531b5532462338c909c3f199c80d851b1c3e145a91fc8a3084a3af291ec039037945ee8bd88c6a477315c478848311993f5e47384cf11f92c6e0c8824903e52ba632684f095af2b5c09d814315c92b5e7eb8ad695ab170429b81ff0b5503860708143027a052458d40e181c204ec0a28ae881c3038456a523983a216aa91ac2c70402334a919c09723e148c62cc83970f150ade0ac82b713e1150629181af0a8123ae26a88eaa45f0ba4910c2c505792d569108b5509ee2d628ecc03123b1488627c8b58a43330c48d48bb48f3f03343cf506b881641aa90bc3d1096212cc71e85f50b61485632e8fe90cbd484e17a8bfaa3ef09f45ee51f384821a72533c08d010a299a8f5cd4303d547961009194961b11dc23c8b0ca0030ff480083faa33f16dc2da88369edf06bc4cb858b1edd463e2128faea317114406a45418b161502879c0ed21e533660ff853703490c1666c8304a27b056c0864e739e6e39ca891c3691ca5445e2ea8ea49417164c505511196fe2f7c0e98bb0a067022c81950f3a31e0c12870c3691a6d1e4e2648792a19310941ea50c382a62e423c9c1650f2541fe00a801101b9418e42d85b510dd414e2ec8ea4a07744d48915039872640e2819c3db080a347a7b1cf6308bd329e16a8ca6a05f0b54157424f919e12f4479424b849e092c5cd41678fce1efc0b3879ea02707440e5826523293ffe0d390529fe7105c36948719046231c85988fa90ab21544384fef81820392471c2df20fd235e46b88e29daf04ec76b4db58a6236d270fc0a91c3d39de09d8e7695a3008c5684f1b82c23c6a7f6c095202528961638a249fab0b348794e6d82aa39b27e8c2cd20c53b3e2e18ece9e9301ec7a44b5383b22d4a4d6c40d13593f1e1ec92449f7719bc8f54cdb8442336a500c0ab04f5274e2988a008a6714cc4e94fa7810a3972774c4191dd13dd6089919e8bbf199c2ef4a49824e2922729c5bd1ca534060ab8d009eb7027c8f24f53859240ca7a4c2eb1ee93d0e27390c28cfb0cec33e4f398b5216bc214902e9e5f0b148844f1f81363aaa780c09b1ffd28f62548a3c99bf00f466f4ed7810e485a74bc0d501b200fc777432f841e0cba73ec1591e490c2618483150c7d39be13181ce893b140424e842d077a0fea372c6e5052d395e29c8598943f19a450f4e4f877638241dc4e4789223bca721c0b7018611b271cc66f059a3c0451c4e2f8bfe3f426a6c2d5055e044c6a64e1f883e1a8a70dd0d91c0937fe27384b1095a05642f886629bfb12c42568e8d0be217d487b86631e1a16c26f7cdbd0102139c5324dbd89ca176c8424db58baa3a942d885c118c936ae2d785a904c2178a6cdc0a703111b7626386dc9afb473c0e78263057935a610381a49ac72e6c1558ba6943f287c32f4cd999b20a5a6a7c2e9143e43da69bc5bd1b7934be0d78b6c987319a41628c389a07101c2184cf980520d4c8e9804e99bb1ed42fa918c9327120c4c94c7f84ce058432c8c7f0cb20584133842b09e6040417e4cbf827a05aa63fc9c905f51ebe29587b50b8636f47c5803904421eba631c5712375177e30384e10bbe196a50fc66906560ca47f4865c943b287c1ed8a1c988b098c7234bcb80ee393a5e3c79d019a1f425cbc2191cad2e466ff865e96d331e463a83b295a346746978df8957f38746818e1294af02cc18b4a55881e3cba529c07d1ea5294609980370261293e01e8039026929362e0909c949702e40854a49813628d601b806491eb235c47a4a2f89be2f424ffc5bf1fa927ee2f38c6293bb005c1048261200d276e4fd89db13ba075459a49db83be074c4ed49fb965627640ec8b288377004c00681ba93e7170410082c7047527ae51789f3157e27ec27d89ea93f72da40ee89ee93e727cc0f181d713fe13ec4fd4a2f945e2ccc5cb84fb172128be5178a3503aa2cfc27d8bca946b278427d8a34945f28bc5e34a47859e04c2522c01500220352521c4231e85290631a863d065128fe21e840091a7133c4694a3d82b644f251dcb230b5528e633782cd1dad28de16682c502110a6614c847919ad24862df86070be2463476a80fb1241264e223835109861172490cb7709e123160b084f09147170410085ae8f6b0f3472d47af80c6027c65f473fa22e44444624717813e018a384c5c711451bce204814d0e8d1a8e1338f488cef024c7e345798f6a0b6c16f87ae84ab0b341964225812a39ba0cec03b1c3d05762f184250b5d)) (q (ReplayFast.packedGroup 6 0x3b1a983c5f120352d060ec8b40a5ff07645eb479f8f3e1f4a402c09517c503de07480eb018203da401c8031009398e0428e628e730b2c39c5249812e4922197c085065d38ee04a8e3a9f7b02547de50dd8be64c3a664c66f1991119e23392fea0a305648284c91858e437219fc33f192139b60548e6c8a5b14b4983514b889e452a24ec4b509391d6e312875a9c3310ac70c506b848e41aa731c0291cc534e600f8d38a4b7024c92d422582820892902c5c1240938ee2038e3a9f7b05047de53178c522db25a5c5bd169511be2e0846e901f121c407530f8bf24c3c8de5315807e0dea97ac4410a394b2625a84c1103122fe8a088bea187430c80d51658b0e0db48b292f525920062989c17d22c202e44e4530d90e6162443752ed891a0a8c71c52e780ea4b9a974c6350c6e08d280cc0b901b50a1611382849deb16344594e439c8603a2453c58f118d226e98684c7114d20362e18ef48c5b406431684c70976226a401c4b5100d18b63169019101a200a963c58d1049207e24388e6898b131440984c11185131625e84c5103d45565a68b4508fe2b9a327c1590c9d412e1b38400962f15fc825857d0712455258ac36f007a11ca475c4cf11d5298e0828a63096217e45b54a63820a12ca081c2c7002a0034889910903f2040c04048798b1a215e43c8856945317b458a434d87220d32449ca291126298c58b50d3a1a6227c25c88b89013122442e44c389862022469c4d511a522ae96392e9115520269768810898713142618808a5f305dc97c5215858a48527f3c3731fcd4bde97b8234a623171c674530f89ba0adc80d530d903212e440448a78976229a985c1ab209d43ee03d90faa6130b3c717530786c64822982d1951c62176c1ea422f8b8a17fc1b48ded045e494a465c58d11954c0e01c803d026d4b5e1b992089fcf161c2e18fe715b6034496b511d8cde31aa88dd11d2236230a88ec4bd22394c066ae851f0886345a97fc0bd0f194bf62c6884ca5f71634480503b8b8a40ea188c07700fe1112183c30706214be626f851ca5eb00341bc92f525af161c8b285ff0aa217d42f792d69477074451d48c1890a121c2c688c0901f121440752f7a16208e297ac5870ab2154c1bc8ec69d8317dc7604ef586e63bd48144ec19d82154a979c7e325e312243e752ef86ba22ba976c4c7113d4bae006806691d723ac46852e9898622fa973c173059a03ec972ca5100ce2722971c0170411203625c880ca23f01d488f52e18c0211342fd52df86de0eec0188472a5bb02345d052db82b612ca96cc235247a08e256fcadf08d94b5e66f84709c37113470d52d582c2020295dcc6125760202969c73322753b261b78ec8a5a3121c3f3435b86b60fea967c4850f9d3b462628ed0a59b131425b88189813199c60444db89b60f4425652cb8856451270dc6011c354b260688d1aa58f12fc25e889ea30b0b1c8c24d23813a348a962c2a31851485617291129f770f4c2d44fb580c204ca752c2df18b634b466b84c9055e03b48064e978cde05f412a4e3982fa38e47dd45d78bae17640404e1f8bae3ed42108ea4983718046354c099c3e196a603cad91d2d2bee03c807d03012a1e239813700763c22541d0310cb9268e07c9180862719a4189921493432bec4d083db07b22a0a4d0cc0707ca2a1a4cfc99f13460f641f289a095f72a2460d83df18112bc657d8af103be271a51cc2a3147142268448134a5870a8c19852c1821e272295fc2a31a4532b6546801d010a32b295ec6031c3e42fa956c2cf255937466e88234a57705fc28f504d89ba413295cc09d00d14ade6f28ebca56b137476a4e8d9d1a12c2959c5c719454ac60308f05139e3a6c8d28134a55f0c0c0f6826b1f0941c62e3909c8cf306bc291867920e116162988584a3670b348d952ad8b8e018411d4e59a2e2274c63c8db49bc717c46f184a51cb14aae29885d50b6149b6163926ca1bb080486e88a2a5534aa415c918ca55316fc1e687b50b5a14c471552a79daa3e642fa86c0a54b10ac27846c1879a1ed436084b0a35f49548d78018a54713742fa85ef095a168478c50bba06e42ec2cf8fdea54337942fd529f8512035294ec4dd1c3e3c6294dc5d51da53c6626e8f18a09b413487b52998baa3e42636c3cd0b7e3b542588c6d08aa042294bc4dd0cce146a949c5c10c7d4a4629885d50b5618d47c85089a11204da634c62718d14a36912801918aa0d861b0846aa50f292409380d501b202f437350518572043250ec0a720a1267e50e899ea50b0cd41a9528398262ec42b38c2a9a4719bc1668d2294632e4c51881d517912d7e0e9890a95ef0a8c1934ab18b8216aa552c5ff0b8a32824d9cab1136607545524a3383aa2bda247ca33091e17c423649e196be2ccc4f081d5167d2d965b2811913394a0605a917ea4ff125c1ea517f892e03c2106c2d5041a314a619c62722fd2c466198b10a4fb0b3c03085c7047944b6333912ca32705040b54b05a3262c1293dc4690f1949de302861ea4eb2dec5b08567170949ce2ea9080a4e327fc2fa8ed493fb077c4fe4b0f98662c3a39cc1790e7149be10382c2a24b00fc892526d8b82080476d82c10bda17dc0b0863f0c9e3af24dfc5fb057626fa6a7c2c51a9d44de8b78a1e962b17dc2f985f90b0244dc58a4fe78b860dcc7f3510b86d24822868c59706da) (ReplayFast.packedGroup 6 0x2822752c60122c5133662d91bf20c63a9426688d88dbb06a467286dd1c1f163c47e46dd9aaa163c36e881f26153706243930a8dbb182c8cf86dd25da06ac967904e8dbb189441188b10dba431a6aac58f109133960d4860f0eda1b6c4cb860f0eda1b6c86388488f53481c3d44b7f9cde29ba56ec2cd05460ca241ac82d05ca20d2554d20b1f45280e0d58b6e93bb022c6aa48519b82147a420c5f5261e11c241cc00d01a6422241aceaf10674bac414482d82fa0b34972482982fa4c4c960475f8b722142369c3a313b913463348c1a88c314ac978927283534a740d4846118ae34dc9b981a9203e4c8455a82cf1c5e183c3b686db0b8a17fc3058a03074e13443699091148d1b4e1d383a31e2227b419083091609134619283230f9911862e285ff0c1632848ac8a0288a7137470741a98c16407c99081a9053e2aa20d4c4530c164dcc9bc8d37156a0b342de85ff0c7e19a4307876d0db61bac39390c708c22dfc24381a888c30d3c4198835105220e423080cb0ebe03b489341a98c1e1db436d90c70eea1d143758b7f097e214441684d11a523d9c56e81a91ec21b4a229c60b26e64de469b834f203e4c842de8ab50bfe315c420845326d921063068ce50eda1c9c41f8ffd1081114e164845302024494884830706120e9c3e653798b7a17fc88e936ca6ef182c976536d853e4db480f44cd85be13329bac0cd1fb33f643065373956a4a743cf8fdca52b17142ff8ca299cb33948634b7fa18e2112509cb7f1426077c5ef462d8c1618b292ac3cd13fe1ed40ff801924aa12cc76a80c52529280e80f8d3707460e9c14f932114054dc60ad8080a6df06ac694536da6422aa2978c56f18f23b6255ac587203d2aa680f8d37074e09f43e649b7956a26dc0ea8aa8a107420c5bc4cb194de32c454c5143a32a3b64104807f1f5d216e42d882ca11f450c4224cdda11e1002427c84f213e33749784ff39fe63ab282fc5c320bd1e9e3d387aca5234a4425292aaa6d7341c34f8238a3af00d464291d6a4c712548534a07883e107433049f996c627e40e98a06912b498c44a53698b0e274c4e8426985de081413450818c0e175484053678bba176c04053658d8a0952707c669204e110c21d916f1d2e19842ee827e850b00e41424db58c0e175494c865d1b6a383a9b1c4e10bde195c74b80f51e12004479a48a1914216e441f485b8b72216a926c1c72499178633482eb0bc1493645985b511ed42068ca8ed90b26473c9264db58baa14c41c284231b6a42029b0c277063e4d7e630851ea6bb0f348c684b10bea19344ff534f8b7a0734990926aa53b0db469b4c65a52e319494e47a7890e1e9a410c82109062052964c2ed021147862c38e52903b4b2440e4f499e923cf2896c6670baa478494c912d03f64d3a622cc4513a5427e84f88e6a6b711041fe5359889231a29abc3770aad3a067408660a2b7456c72742f984ce0be244ec8c511394d56212865aa6a716bc2d485dd1e794506982833d1c61072e0e58d2122814d3e27182f2998318dc9a7851c901746d432d459d8412330403d807f0bba202c33144638b3a118a9a8ceaf021e056c330534f8752146a9a6c36f1dc14d2e2d585ad0a6a0f529a4cd3123b6197a9a3c10d02b2056c32f534589ce2f429a1c3cf256b176c2d44dffa40a00dc4f94dfd9bfe37f28dfc8e70b6a22b284ac653236a16a2436cde510da006217cd09505f212ba7ddcde51f76006287ec3a708d540be2158daa9d233fcc1fd4c658be23a448de4c458a6217543038c65252216ac62290fc99bb121c84f45b790de16dc4164c53a05e3374629446388c61972360c4dd25464ad43609306a27f181c2be4ffb90d212f442f48bb8b7e37b2429c8bb227d20c641885b7111913468df84d11ff51e3e3c782db10a533760f680ed19b94d061b18018a67f28bc040457d8a623c8c632857ca67b0af417d82bd02b20b0a47ad1590ff1213e47a884ea13f16dc42249dd873e147a140cf370501114e080845307a612ca444c07f213d21b64ee93308f1f21b416a88888dcb01dc03c85e28c8f191c372878ea5bb104c96e533ba67616d42db883287030d0c1c08daaa67720ec2dc889ea337466c4665339887a4cde2df840090ef18a443b48a58f9616d43f744c18982229299ac38707653596313862910c52196313862910c9236e6b288daa6670c441d9532f89d24cba998c3cb1cb5443688684aea65f235c613532d864a27228cfd19f109216e4458532ba6561eaa47ac5b711f5235e47a84cb11ad4cae2db87eea6530f2c718532796062fec14a8bae8f2f1e5c5b2c2df0f41224e449899493cb2d944f25325935e074c4d8532388524212449ca5b03aa224a990d1cf18c6465293bc66d24ed2e8e5d185610ac630625d1cbab0abe2eda504c15d0b550986130820893fb37942d549ed93fa28244f681d916e527f65d189fd16cd4c7e5b08a7104222e6a98ec07700f6060a98dc01f003a010a900c08d02dd370620e851a9a5734c48ed901a902f01fc69548079b82146225cc4bf0972131c40b44bb897612e4403514184ca1972468cfe506e648040da8d1a8c5b18bc31648bf917e450425b88d0903b234425d881ca1bb43742fd4ff3a3860eca0fec2c7050e07f416189cb14951276265849c838b07147f94a1da4fa28749565319a39e08d2987c0d301a2))) (q (q (ReplayFast.packedGroup 6 0x7fc40b4eaf814a100241cc05b1071017e02f836b24a5396e97791b09b771b9c8c58ef686b716fc1e5835a9b2b017482e4b7997ae2de40ef8a0c9a9307fc95643fd8b7e0ff42d48e5b00ae40c2677d02f0b51339e1e5801894c7330c1648d950bea298a661c5bf0592330c85c8d94998704049ae48178e6646ba1c1c43f19cd0c4e16685bf0cd2419c26883831a9e0c4c0b9817919de16fc1668cc3102e0ca2677c5bf059a19a46774c7189ca45ca4e4c5bf0792107c1fd43838b7e0b34334832b198635221c0c383070115f62df8585072615f22f6ca4326a90cb62e382cd0cd2419c95985ed1f22330c63880611e0a272405c8eaf1b760cb2757ceaf13fe196476a4f918cd20b34174914f21fe43dc965865c99df330c8338cef226d174e30585d29ecf02e43c64d4985d20bb46a4805719de45ba6a4c2cd1a9204da6ddd0670cbe19740ad825b1b76043c25483fc9e8f16644c14f1787460ea44e74ed382c205649694e9f814a339a70fd0071e46081c00c4dff879a16fc6d9c057087e0ff26cac3cd22ad298e1e689ff1f32298c9524d738b7e0f344ff8d690bae36aa6b4c3cd01f612c26a4c9c901721e347c5810e9a670a8c4c142fd82c20bf412f82671e45328e00b90689067328c7a9482d905a20cc0874d2383720412677c5bf26ce47ea40bc8170d463e347914ce5a3be473c4e94cbd84024cf2651c207222517862ea913e8bbf4a642f085df09c64aea648c66f058a37c42f385ed0b7e0ba4659922f21fe43dc32e815b1d3e1694220817f26b60fec801832c98b71bf46ca44cd879a228c64885f5099930c61008ebb247e3c5c17245d984023b4c2ec933c980f2dfc5c1c1a71a512a1e1438a8696ff06a45bbd2070fdd0a6616d8c5b0dc60a625aac60b259e21c25a7d20711192c26300844d2546437256ed29b22592b263339178950f14dc6b448038972200a51cc2cf2561129e2de84a6945314d49a144bb8c0237c225ac4b50975289633792f893e714d49984361889e0d82471ccbd21a121e63208878915718f45434835806e4a32411c3371e8d1d5e01b9286899b4aa495344a780fe490a231c079242d114e2648b5484a3301c77141058352041441184cd08a6118c12882e905da129c4719366894f0bac25345d3859a19a49614251820a114c23188ab0cd209441768f910b822ddc8c04251820a19a40d48823099a114c23182e9106a22ac79d830d05d60bb4088860b0b3239bc5c18bb5169e46042018c3104a2082c32085c113e6108c6dd84270b5a30948d4821b012a174c5468757004e3fc24f9c403186209443208c2d251e050463c8419235230942e980951ed922ae0d481051046133422988ab08c5238e16681791fa201546b7813701723aba455c2cd0c1619a42e08fd1047a45bc47184230b5217a445548e38b820b343058669210a179c455cff5258520d6082846305d6114c0d48823094e1332414c2a31531129e2e08fd11946179c6f7446388a6182c08281a9104613343348add04f20b34231936702e635ca231c5c10cd219742f38c6a88a706a40828823099a114c30585d50bba118c151882888c7182c2ee82cd0cd22b7413f81791ae5114e22981a9020a208c26686690c16118c17582e9094e0a8c6da81a90c1620a6737859913e633bc54c44a785d20bb441484a7204e13841518d231069129e04f8ee7105a00347574463859a19a456e865d0cc236746d485e709d6440c41493631bd9114e08286690352208c26692e7059a182c22988ab05d60ba415188e30cae13946f781790662497c04e8133094e28f44f99117255618e423149f38b322dfa471c8ab020a19a4698860b054606a44119299210a16642f88b09185a12b48e1847f182d22ae30581050352208c266866915ba197433086070b321b1415191db11a9208e334860b139a4da430385d50a62473c32e92910b5618e47d546dd8b8233a2266c10519ca13348b382cb0cd217040d48ce90c93418c47344cda40e06a4672860f0eda3a9436d8d3289870b2c33482e9038b0804512902c820b130c2c781a90dba130c70781c5020a268c26641058c1606a436e84c3020a0714266c8e710de0b7c3244105a00a08049028279002227342988ed3247e42d42eb82e5020a48420e2c4c30dba06a430584cd1c1e163c0e244cd8b82161c8b18fd1257e17ac2f385e9139a09dc51c8e1f09b616bc63c83d50b02005c6a441c58dba130c0d484cd1d4a082c2c6886f1a66231c41186d905be033462d86e31a5a335c1568297038a238a266c6dd09863a9433785870352182c80292051bfe09dc13c8011139a3b4c298915915560a8c2eb8f67216a2b2497c83911451130e90384c3035223f2261d207035222c44f984bf1156130c7d1860f0ed606a4266907493e73e8c0d488e69157481c7d181a91156239c45888c7091241d47eb874307c636ca261c4c30dba268e2e0900513e63f4402d89a305ca48fc2fb8de501fa3b6a7d1c4c326ee481c26186dd035217048b18fd10bd6442413b84db21a63e8a26dc4db267d442630592be898706a4261920721b63e8a85ac8a3247e0f52831c823216a231a261c6dd1d4a130c3cf920c898706a42618fa38c4a22946a34d33a2f6208a5b5cb6b09e1268e1008c912422461421289a2947305f4165821b026634cc51c4f678b82080475e89cb0bae) (ReplayFast.packedGroup 6 0x4dba127c4c510a637a41278ff505fa12f446590ec85fb131416682fd1df223c217ec5bf22350abe88d908f0b8e131415782cd0e7e0f34531870910c20d8c20f83410bd618cc2f48ed50c8a414c17e914486830f3438482cd14c621841b1841f00c23e2c4de85c70c7e168c3da8dab03fe2484435828b068121ae2e383cd20a61c24030927d1fa24cb46e58d728b4717dc2f785370b460d04956436380c23e2c4de83cd0b8e27fc56a85ad0bea17dc2f485ef03f646341b183410d41218619692b302f205cc2f4936713fd1cfe15784c52236423c6b088610e7e481c45f4861a11e446c83882af855e446a37bc10104021bda157c2af211e21ac90384c510fe218439f8a63098921ae26280c7110d218643082d50559218643084bd10d50abe157908e937b03fc22a918c855f214c262911b210a26f4262911b210a0aba4dec0c7059e04047da8a1d1de2328c527910691a31704167823d046e016c7c848cf82be3a1a157c4c5059e3eac7fd88cf097a0abc47948cf859e0abc4674887918e12f4473452d834e2ad2064cafb1796415c6e380c886932abc4de81d5156d031e16780c71e0a3ed405c834886c71c246e584ac818f358416785c50bfe14ac6f880c70692184c1b1846f0c9616aa1b1c0c7069228e42ff852b0c26358406882cf1be217142968dbf04320a741b48e530c2a41f478b8ff1247635d21a4c3490a56416c50d8d4900310d261b18886818f28e41a482cf00c204d40a788d1147214ac82d85ff1be20b9c6b091230ce249548448f210026031c2fd860720263f0c6cd849524760a846ba4a398bfe0b3c6f88d6100c217146f6851508de3e1c0fd81748a5b358450e43499ac23a6c2e28015002214b41b18349221e062478b807b1f7e28e274dc3691d3535862ff92b300c20b3c2e2852b1be2358496b90f920fa226418e817902e63e140fd808107923e1c8748ed89ac314ac82d82cf1ac23c147da80b91fbe4ab469b81ff26813f7e2a68887143535862e285ff063a05e40b9927d1f0a15340fd8e9b0dae273a696c1d9136933d679b92f68def49b47ef42d98c6a0b3c02a91e314450ab616c80cb051e1b6436d8d2d0dee4abc15642d980c20b3c782813502ca43ca157c2d900c233d437b86db0dd60a3c84382ae99eb33d46b0816504d63ed493e80ed1ffd28262e08ebb040217dc50450638bfe418a832c08d1a1505c6046817097e32aac903882690b321649038854978709940e88a0894572f0c5f881d914552c3e2b882651eb127064e089ec961b2c34587506189264af277dc4cf1df6431280bc34f1ca6405a7abc02f1bea142c21e8f56a03312a48da4ee7883a4b52734cee7203204da719c00f1cd131fe7198c7ea0bb125c27448b584ba10ac28e475f8ebe22d27bfd303036d3d4e0698c549d8f36748324de9859a17fc3348de899af058479245918c0a1642618cd7b0269228e1bb8d368c33170c76391191ea51766295905b058e080475e88a32652444c88391fd1862176214bc2970c32335a0e2c2e9058a071272bc58d1a51071617381c49c83454c7204cc3a1a622325cfc1af0fdd286e0da81b30031208698d8046901f203c4104a058bf6326c06291ac93ef286c4fb81e503ba2e7a4fbca0503b627da61bc24d186d32f6206869c97eb0f945f5c6910e061c2c19a8dfb06aa156c72b4bc98c6a10025b1c7231a052cee09b81330172471a417c1af035620ba588c66d04a92bfe31b863504fa357c6d8823a95fb06ac41d4aeb91ae481c46d49cb99860f3474d905c91bb38c42538f3c899b0b1c2ff84cd0a564794100905b13e6444c88382671db6272c65e8c5911b92b8e2468ef68ad310f482545238b16148c2b4423180723d5c57182310a1528ce06c8aa093f310141ec877e93d3008c02387f1011a2cea475cf7f1935236e47588da938b03a4075800d00ea01224e1c9c317e91e8e5198b110f45270e5f58aff08ee2bf24e0c9c515d627040e989f908f6270a4e0c9e908f62702575cb6303be07645754b719f6e1b9483085e2962309cc3d547bb8fd60b6c3dd4aef97262fd40e98bc8946709cc3df49c596e211ec5778a3313892c365868b10a22f14248d184ae9b4301fc6d050b9826e42e409a4d579b3601ec6ab5109a39e1b141194ef19de23f02881c259199d2dc64fc8b70a1ff39bc8dd8ccea1fb105c20a8c149f8718dc7e18135029e4712874c41f0bc52b6e0d4837315b53f967f281a88f5b0ebc87e41b183621eb219fc465067e0eca86ecbab08262eca869c273109143462408e392475433686890cd1ee1164e2c991c30702262c76c4d0d83220924686455186da21042a84b239a422c8c66750d18b8a14bc0d98556a19b17d482c8c54a173053c6cd50858bfa19946374fa3887a123481592451f4613ca834d1c31d89418e2de911ca0bb170c2958d37079a4d4a817c52b141140b66938326a00700e48665001889a40027fac5c91fe9400630090d921d13fd629589fe8a8b15144204ff1832628ea7ebcd1d1d2123c647884bd119916162ea85849f57221425e887c9f4716fc03c83c9087240021b5c36b00ba3e2a7ccc0d32699221e1e58e9a86eb0d84457837501a611ca43fc87f097a221a447c0390e2d12e67e2846a896b12e425a4803911e2e3a260c4e5010112d640184b5098110fe03c843f26693c8e2eb8f229f23)) (q (ReplayFast.packedGroup 6 0xf9421846d58786134c04c864517520274368c3a311bd191604c89f51756020c01180470d161a1c3918441175e026c59b809d173a101c04191f108662eb427a8a3d163a04ec33b91f30dd9134e1cb84d314e202642bac09d11bd134e4a6807907860e2c5d48441175e020c1f284d3173a028c4fa8bcb18be2edc2ba8e7f0ca631ea2bacba908822ebc1f2804b0786020c4a685750c8a2eb4202842f09ea175488f4645a66e1292269c39704d60e6446f43c388822ebc5d9864509f613dc59b8bb10142029c4fa8b9d07862eac1cb8b52878701d403b807908822ebc5d984fb166e3ac453880a113ea029c5ce84f717620f0c1f28ba907462d4a1e1c3c3175a01d403b807908822ebc27d8b371d6229c40538b9d08121b441078b9b0b4a2edc123906b0f02134c70687208da301d403b807908822ebc27d8b371d6229c405089f50812020c7e68da2878711045d784fb166e01d403b80791d6229c4204833908822ebc1ed808307861bf4671464588822ebc5d98645175622fc538873d166e028405389f5173a00743688bad0daa09b44ee46d1814227d40538b9d155e11045d7840901061b44217871b0d1e1c246d146d1814e2e7405089f508822ebc204808300f201d41eb83e50b4a2ea45cd8faf0482314c69286d10d363e940a38af91e1e2c72629c20f04820cf40f98f15031a2d848d6845516a611fc749886b9b062be239ec441175e36245578441175e102439e89f501462e741228241174e2e6c435871b0e2616945d6833907b629541e0847f163a125c57c82b91a011cf60a08aaf0b9211045d78409010601e44a78ab70e3a1cf421783d707b60f9c1f483e5175a2ea47d785a5092e092c67884d8955f2edc5578b9d014627d40538b3708822ebc3bd8bcb8e3a2ade3438fa6955f11045d784090106091c92487190e8e320450dc14b06c522fe5d988bf175a02644fa8441175e2ecc5318a1b1751298e4fc871b0e263f1a50dc09b166e02745ce8441175e286c5cd8a398482362250dc03b013a02643e68221201e15345a548f18b4a2eda45fc09d173a11045d784092482026c59b8441175e286c43f46459766191445f8bad11e229c450dc09d143523c65d98645117e2eb447889f50146286e50d8b9c943b38b47d34a1b848e0904376c6ed176d23c62208baf0812020c72f8fa6917f11045d78409110e1c7438d86870e261a3c45f8b9d013a028c5388fa713e922fe2208baf048a09045d38b9b117e29c44788ba9071a2d4c490c38f13e923c68058e25092e126c0889051163922fe135809911be11045d7838d1f8e2ea2443c441175e020c21783db14e202749208b9c8c8b11045d78bb308121914538809d01362e744358b3708822ebc43fc2250e3121ae2209241175d19162208baf17661024041864515f2052c3a38719085e0f945d484790f0f0e2c5d8464588822ebc5d98409010601e403b8645166e028492589f5173a1e1c430cc8110a73c4458e478788822ebc0418719085e2d4c1f286f3871a2ea236ac9f5003a2e742208baf0812020c03b83db13ba10bc105820f0e321f345cd8c810de63cf458e82b9174d19162208baf176610241128441175e020c3418719085e0f945d4838f1cba27d22d1cab308af0acc5d644418106027c0528a7113ea007402380a9166e115c34486bf0d0a1a3c34186af014a27d40548b37013e29c40558b9d010601dc2208ab302323ee47548169065e2d84105830117363cf40ca8ba705523c2c6f38b1c8883168c5d886850d1e11045db80a513ea027c53880a9166e02ac5ce80750c8a1b545d5847717660acc19786ec8567044408a8b1d01720aca39fcd6b0e13083c376c5a517351b5605280ab0da9191605280ab175a19145d586d58726237a322c5a317621a0c3838441176e02a459b80ab173a1034548925b08ee156c5d38e2b1765168e0548b3708822edc3178083085a02ac5ce809f14e202944fa84810c8a2acc1c885a28c8b1a2435f86850d1e1a0c4a781191d523fac657816b02d20cbc25f826f173616943c384ef175918be0a0813f17663c6c5d345a397561a2435f8441176e02a459b809f14e202ac5ce808300ea168c20690dd175a141478d8a3d174e2c741808e708b471a0c92d8ba71e362ecc23f84c59a0a2be2220c0a513ea02ac5ce84411762079425ec3a9176911060558b9d048e02944fa809f14e200740548b37010637e434184411766105c0a087468883020c05580a5013e29c40548b37097a2ea44fa801d1bf21f34342868f0d0e2e742208b1d022a04ec731832f009a295c7d68bad1736082c5598415007a2eac2d3859f2072403a220c6850d1e1a0c25e8ba901562e7412380a513ea027c538801d01522cdc041844124b61d1c5d3813d15f202fc26283df175a12a43538d0102220cbc15c8b9a898b0144027820f02223d345cd444180ea01dc20a841117562eb47d084a9088232a225ec0ab173a091c05289f5013e29c400e80a9166e020c1c48bab082a37e4341874708af04ec09e8363963a0abe7888af8849f49ac6e44217842e446c15784c510a6298c1278ffb1f56221c62986ed198a40d217eccf317da115a10bc52b2236093c157862f0356431c36f86d510a61ed40f6821704e63eaa127d11b05fa481c127907d110d093e12782fd240e221a127c2fd055e093c47683418b1a) (ReplayFast.packedGroup 6 0xd9459b868101061a645d340ad80022ea40798365166e1a042208baf010604440568b1d0786028c04c8b9d14e200a41f28e250d261a5c35f87230f022edc63f8ba7060209140b6878309fe101c5d8864587322eaa1e1c0ad163a04440008ba901e60d9459b868108822ebc04189f513d2008c73286830d12363c53886af0d7e02740b58b9d09ea0c046548ba7092e3fbc13ac0f1016a2be2056c11100022ea40798365166e1a042fb85f30bf211045d7808300ee253405689f513d239943438a71013a191402a8057173a26fc7d08b9b175a10148f940ad822200045d48365166e11045d78083014602645ce8a7107ca38942ba86950d2e19ec3918781176e31fc5d3830104e9000605689f500020e945d84001815a27d404c8a7101462e740798365166e1a042208baf010601d427f83c3022204541598b1d175a15d44f8840513ba0aa415d80011ff22e6a1e1c0ad13ea026453880f306ca2cdc3408441175e387436187230cea0f0c19d833d17562eb41ed8e3a8ceb11045d78365166e03cc3408e1d0d761a3c27f80ad13ea026453880a3173a020c71b804f0cea0f6c19e8bac8d0304fc09e8ba70b9f3fbc57c43c3813229c407985f30bf22534013802516c22acc05d9182815b0d9459b8441175e01d402285cf15f204f40568bb109fe11ec5d5838d08621a2434586bf0e46410c3408bad07860ace08c82b28d0311045d78405110d07c673b8b1c815b03cc0228365166e0e2c5d580ad013a2e742e78af9027a11045d78407010600ec35b868723e62e6c0d085f900ea1a045d38677176e0ad470c80c51f3e07c235bc04501e61f3421881971e391a060228365166e0e2c5d580ad013a2e742208baf080e496c34183a30861173e07980c11b090d962e78ba900f201dc7a28b9d00ea3ac453880a113ea03cc2f985f908822ebc4a68fa70d061b241b283d707b62eb419e9019163a19d46cb8117156602ec01f801919be06845b08f15173519d60798077041608541078b611736065c020910704110d967d386850d1e007407985f30bf2020c03b894d1ad63f8c027820b041e15d45b0811117362c740cb80411c0a082408b910706ca41fc55945cf80f201dc7a28b9d00ea3ac453880a113ea03cc2f985f908822ebc041894d07ca173c58e8e651ad6045c105821515662d8405d803d19be381419985391fa5173e03a807700f23ac45388441175e0f947a28b9d014227d42ba8d6a8b47125c2d1457581e617dc2f985f900ee2534105820f0ae9168e8058bac8aeb26fc5cd443193ea3e9c1e1c57514e10aae27f89aa81e703cc5d8807505562eac23d80eb15f10aae1e18ba908620aac538809d08af0e3446f43c381e62ec421889f5055629c404d8b3708822ebc27f809d173a0f0c1a7864513d21a2c391924913f22edc5d683431c6a15bc1dd42ab8b462ea41558079078601dc22b8b371e8a2e7421889f508822ebc7d38d6b0d061a2c10786fd0e462e6c7018bb70b4a3f1c5d645a3855601e41e1807708ae2cdc7a28b9d086227d46b5820b042a083c5b08b9b0082403c2a68b5285f310145d642ab80f20f0c03b8457166e3d145ce843113ea13242208baf01060f5c1ed83e707d20f945d68ba9067a406458e82ab176e102c1238fa70d061c443a385cf028a1a02155c3d7078611045d783db175a0f945d4833d20322c744dc84a500f201dc22b8b371e8a2e7421889f5129a16942d0859b173617ec120820f0ca60aac0fa8ab70d990aae4a682a905562e9c18582f888af10c44fa801d01e62ec41e18441175e13fc6fc86850d121a2c34786bf0e463b5c58e85a31752115c1eb83db0e11115e2208baf010601d47f5804f085e2acc20284568b4710c44fa80f3176200746fc868b0e461a143478441175e13fc1e1807507ca38944fc8feb0b450ace1598ab2886303cc5d883c308822ebc0418075013202845388b3709fe10c45d483e50cea044408c811515662c741598a4b175a125c2028c5b201519d604c8a7108822ebc2188ba907ca03cc5d880a1166e13fc0418e250d2e1c8c21a4431886213161c78baa8863026453880a1166e03cc5d883c308822ebc2188ba9098a0f5c1ed8bad067a26e480c8497163a045409d867501e202bc05a8d8515f119d635b87231fd913162208baf01422cdc04c8a7101e62ec403a8e3b0e361a3c7f58ab308f61312269ca4b163910c60508b37013229c42208baf01060f940148e3b0e3a1c6c381868f08f64a143f0804f15f211645598111202103ce1e18441175e020c2698bab080e1b5453880f301422cdc2188ba907ca00a433a8ba7075e2ed4681871d0e361c2c389868f1bf61bb45d184970ad519d60508b3701462e742208baf0106091409f867488630e94079c6d514e2134c5d583c300f201dc4fa80ad166e3d1407987cd166e11045d7840701063f3403c80771e8a2e74284801d0106368c027820b041e04445cd81851e7a30e46e940f387861b545388441175e0f945d4807900ee134c5d580ad166e3d1436840ad94e227d400e8441175e101c0418165156e02b434886b30d7a1c5438e826b1f4e1a0c2188ba901e610bc76b83d707b61c8658e87098efa2eb2079c441175e101c04184f509fa32a424b86ed07b60fa45d684a9163a045409d816901e61d1c16b8c728ddb020c03a8feb009e26b42d14431880e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc66f427588d22ea41e18baf08b209d45d5833507c20f8c4fa802307f21fc21f1c0011a2d0f862348ba904ea2eac00083e107ca0f641f18a71149200dc51a8b370222048458e867b009227d233dc13b012a1fc434186890d5e1afc0b584fb1766362c57c847d18d2275213ac469175200041cc89f50fe21a0c35787cb07ca0f645388bad149228d463c8b37022204840688497163a40346c2813b04e919d63f883d9066e0fe6626868487870f0c1fc8bb10002111420e841b176615d623b8baa87f315d433a8465075212441fc8e53176a274c4e643f98b9e0fe476246758786168e00085a28b9f13a43ec8bb28b4710642224575878600041c48bab08d22ec423b8bb30883107422243f9a5b63a1a1e1c3c307f215d45d5838908360d840008ba908d63bbc2f885f50c3e0e541c3839313ea41f458b8441194a37ac2d14441804617c430f85f90bea0f5c22c8af90b9e2cdc6fc84410d0a0fb43808bad066e0d4a2e7c001191e1a8c2d1cbb30cbe2baa2bac3f917620d9c7778477176610dc275815f0ad711ec57c443188f22be21fcc3d708b20eac23489f51752008c1fc839117564a14382868b1f4e011c538808f1d062e721fccba9075627d41fc8b36878718d41eb83c3166e10c41b38bb1175211ac77785f10bea17e405e80e915f211044fa84d9872a134e23d8baa888310dc5d883d708b225340118df90d0a1c04942835317560cdc1c98e7f175a2c5c23c85a51766477c274443188b20eac23489f517520fe604680230722011c5d586850e024a121e1c3d708b20d9c5d48d8315f20f0c1d583a9072227d45da8bab00464a1437f870708fe48b45d981e5176e3fa45ce43c39b062be45d88ef3191e11e45d9436587122eaa15bcd5d166d0ad606c80d5017a11aa137c48d01b109b64fa8091129a09b4185831d174e343c5cd88df0f9a153466d426d8076000464b83f91e121f32104c3a7176906866ef8af882db02dc93d411b81163f3402740f3881610245db8fe9176502b6000804880a70f9467c4051800239541d28ba9163a2acc0898d8517660eac1cc8baf21ba025427d82b3004f341c5384001804e29c404c809d173a00045d98051166e11045d78a391736014c11087cc80a7009c538809d173a00045d98051166e05042208baf09f61024079808300ee068410482b5174e0c0408d402780022ecc0288b3708822ebc27d8409010605b4217871b0e321c7c34786bf015a3ef40278027003a08945b089f50d3e2e741378052815b09b45598051166e02b403a8111022a134a0b6c441175e0f940b68ba884db11045d780011766014459b84fb0812020c012811905662ea40b69149009d05b60568441175e01e41eb83db1f5e2eb2028c001176603cc03c807500ee3ac40538a71173a05b4559826d0d660144105820f0aea2e6c58e81470342082408b80b31c0d0146136869100ea01dc03c8eb114e202844fa801d015a11045d780831d1e2a740288ba9175a0f5c7d7426d80ea01dc03c8eb114e2028455b89f482db01d403b80791d6229c405089f5003a029c07985f30bf211045d7894d017605b4136819719be0ccc46f81bd036e14e42a6820b17520f9474791d306a909b605080a70f9905b605380a1007a1f32056c00101e617e424b84af015a04442208baf00022ecc20480f300ea031415b8109174e0aec0a68b9b02da29c404c809d013627d45ce8b371cea13ec18086bf240105b607980ad02220adc5d380c500ea042415d8b9b00022ecc0a68441175e1024041816d173a028c4fa8ab724b105b607980ad0222031403a810905762e6c15b8ba7049600045d9814d04d6083c0b689f501422cdc08c83c3156505b62208baf00022ecc20480f30bee17cc2fc8083129a011400e90331a3e1f345d683e5140a2ea2056c441175e00045d9840901e6020c0568a7102da2cdc05080a713ea2e741b2843115f209b44ea84d9163909b600e86b50d2601cc136804c89b3029c5ce80a113ea15d46cb4431818235fa1b2c0011766051c50d416d815a29c42208baf00022ecc20480f3010613ec0b68ba71fde2be41598ba900022ecc23f84790f0e2eaa159c3e5229238920b6c001176605042208baf09f602b4538808302d600045d9814108822ebc27d840901061ae4361873b0e461364217864307b62edc5d685a504961d1a056c441175e00045d9840901e6020c04e809b173a2cdc0568fef174e0c041228fbd10c21ae2056c441175e00045d9809b166e13ec04c89f501062be465f86bd0d0e11fc4f484310de62eaa000c0f308822ebc0418365166e1a040008ba902da27d44f480230d061a1434486af0d1e1afc2b58b1d015a38946c7816b14e213d404e8ca9173a125c18080f1174e02d42e740ad856629c41b28b370ad62c740898ab3006e03cc05d80ad01a915ae0008ba908820d940b689f513d21a0c37e80ad01e62ebc03a80c5021640f42d142b380022ea4220836502da27d44f486830dfa02b459b80f3175e01d408a82b3163a2eb4062810b092e402a0b6c0ad06ca2cdc0798075013229c40b6811502322c7455989f1078700c494f416d80022ea42208baf013229c41f280a3173a02b40798365166e1a04712868d0d2e1abc3918781176e05b47f782b70ad62be49408b1c82db11045d7809914e200045d48e250d261afc0518b9d01e6) (ReplayFast.packedGroup 6 0x275424b8faf080610ca094c3a11751035e1d08bae805300a40428087056e27d2014c11100e613d40148bb101ae2be409483ab07322ebc5d58407056504a608884f513ea39945d78511166e02d465f40d780522ec4039811109ea000405b8d851766345c4fa8e65175e144459b8141143902d655b86bc805300040148af9016a15dc58e807309ea3e9c34486bf1dae360c59b40b580522be40ab8d0480531204014811100e613d423d847917562ecc05a811d166e32fc35d868f009e0f5c1ef8fa1175902d62138029022201cc27a894d163a050c05a80d707ae013c34686930d5e1afc0788cbf092e2cdc6ea81291175035e58e80b50286109c0398e390052044427a894d129e035c027868d0d261abc35f80f11e5632fc24b8b3718f237540948bad1bda1edc24c85b3194d035e1a783e507be2ebc5d68c7907263bbc80b4073800201cc0b68ba901ae0eec088818b07ae0fbc53880290aee08a67d380851cc1062e03985a301af01cc13a8001045202dc68b818b17620ea41e086d101ad0f060b68ba90002345c4fa8023175a04441e08a711f4e02141ef8e60878308a405b8d8517662eb40908b1d0962126c3ef418b82da2ea40008d1713ea008c1e0818b14e2134c6fc867b024e2cda269c18b14e200041148d1713ea05b45d48bad066e1a0c34486fd0d7e134c0af815102ae2ecc59b8b1d233a295408883d71469134e341818b14e209d411484d3078200040398d1702da12041db841b010208fc0c58a7107ee27d45d68ba9129a0444093812d02422cdc31f8b1d011a2b4409d8eb317662ba45db44d3816e48920c5c3c1176a000413a82291a2e05b44fa8ba9175a0cdc731808507be04447e9853d16c200f40c543c1800208a468b89f502da2ea45d6833700e60e4c5d5840d09a629c47d383df0d0611dc37e8bb3078210740af8e8889a72eb40398393175610340b68ba9000208a468b89f50046134c088812702422cdc58e808d1bf22b4409d868317661d1c20e815f047e0202269c03704ea062c114c07315f208a41d4839309a62ec2114caf9175a08a435b8bb08da300f4537422980e60e445d5840d075627d45da816d175209d423f8bb3083a08a408882d7166e1bc465d849485af10740118bab0002023409e89a91b222e843418ba30d5e1d1c78d823f174e020416b815b1e562c72114c073083a0e445d5840d02da2ea41d58337000219ec34186fd0452111235bcaf900e609d423c847b17662eac20e83950d6e120483f923b19120e1a35bc9f509022eb40b68ba904ea04447318a71024248ec3b491210c4119ee4fa8fa711be29bc6938a7082db01cc1ce838917622eac2b58275243d01ce13a816d175200fc90e8af900e62ec42698baf0fce01cc5d884ff166e19ec5d98275084e1bc43c5923a8d6b025400e8fa70d0a1a2434786bf009e3cc476b83d70e4119ee13a867b15f202dc0b6878d175119ee039843588f22ec21e1c9f50ef60cce0a080950e3a1c7c43f86870d7e3e9c725920114e209c45b08d27173905b60398bb1175e00040b68bb309ee10241998b371a2e27d43f88ad10d16044439180bd0efd0cce0b68bb300e62ec45d784310002054468b833282db05b459b8d5d000205b459b8155175e0cce4fa8333030505b633d816d07c627d20b6cbaf00e62ec427f80950fe21a2434586bf0e4632fc08880bd0869000e5da837d13ea1c2c3438fa7008e29c400188df14de1d8c5d1825b1ab101ce5d78001078615dc03983ba817b00041eb83e5146a29c2039c07317521fc434587230d121afc34186af166e025413a80cb022239945388121163a04ec0b584fb1766362c57c89d50fa647c43924073966e02f4039816d15f101ce1c58bab080e0e944fa83a3012a09d409e847f092a2ecc65d807309d2125c09e811104ea1ad44ea8f67163902f61c58bab080e0e941d1803f166e025413a800101ae411c05780bd016e2c7456b8af908fe12545d98cbb09d2125c35b86b501e204545388eab07e212ca35bc9f500e71a24039823f1f4e29c446f85cf9ab229ba1e1cbaf04ea00041e18ba9007e0e941c58bab0b9e375c0c58bb30d2b11fc57c45cf975e27d40488bab0222049c08e8a71163a00747d386830d0a1abc347804f1e620f5c5d6927b02da02bc57c814308fe03c44dd8bb287870f0c6ae89f4878709d406c83338222049c19943bb84ea0362199ce6514e109d613a8bb107862ebc19985cf17523bbc34a839b13ea1fc43458723077627e45d691c318f215bc1eb8bb708161dfa2e7c33304ea2ec41c686948b13102427b91ec866709d45d883c3175e000419985890d6e0e3c2e786d1070a1b5427f84f7166e2ecc0aa8189179a1bc430391368dab4b443f446d19762393c8ad807d1766341421845cf8f1632242e7915b20d11ade13a8bb10d2b2eac340c47708f62ecc33dcd8b15f116265d88baf17523bbc1d88c79175a0f643e283bb89fe13dc59b8cb517650cce5da827517620f0c5d786e706ce203496f85f118aa2ea41dd8621056a273c3d3833316c21a7c0ca8b9d1736083c53887571c162cda199c53d103e06c213ac3c3175e1164000846908ca2ea413a83d7066615de68b89f487f31fbc1f0c5890ff10cce4a6809100461fc4342868b0e021c8c942835306b22eac1998337072e2eb45da91c318be14f45db8b611d0a)) (q (ReplayFast.packedGroup 6 0x60a288d18f228513660148ab3023213ec16e414580522acc08b80b30d061a14357868f028a03c2269c02915662c7408b89f5010a00045d48e6514ae2ebc5d88419056f1444222414580522acc08b8001028e05145d98ba708463e347a582b683070f945d483d700522acc58e8117000213d480489f51b2e082c0a880290002039c5e68183001a22da25cd2371a01104e20983ab13e9104e2098bab00522acc04684b90d121afc2698111023229c48cb84a9017a2eca269c4190002111427a850502d605045d944b9811a00a45dc8ab2882700a455983ab13ea007c0468d53075627d4046802915662c7409d8113090210b41de816b0e8239da094c0291566044c0598bb10826384c09489f4893300a455983d707de3fac538445780021b5c20c802915661acc6f38457173a36c412c8d6288af00a455980b302761acc078849700021b5c21a8bb7012605ac22b8bb109320e445d544998276105433b445789ea106427c84eb176510d612d8267173a08c45d3441380522acc09d8e1d175e023452b8ba907d6125c73b42f7827600a455980b305ee27d40468d3914ae1acc5d480f107c7125c1f542f789b22be2157c395175508c6049869882db13d40b68b370a2207be23b8bb082db104c0148ab30002050404381191a1608fc36b81570d2904e60148ab3004a104c27a80b3028e045c23b8bb10a222cdc0438ed71c6e342c35d820b047e1ac40788de7092e0aa40f78c7525c62e6a05ec47f055d01ce039838f00e62ebc4fa809100522acc00f84f500020e2c02386890d161afc39180bd0866100c2058e090bae2eda05ecbb109ea02dc5d9851908f2054457c40b780522acc0af815502b62be459b8b1d022632fa039c4f5175e00a45598ba900e602dc09c839913ea1fc404886890d7e02f42048bb30a12056c59b8b1d022605aa05ecbaf13ea1fc4345872309ea298c5d6877f24820f5c5ce84d318f102de0398ba909ea2ebc05b85091766102405e839913e902f63f880911cbd02de0398ba909ea2ebc0148ab3166e02541cc89f50fe2298c344868b175a1afc39180eb15f232fc0898b1d015a1dec5d940ad884e470c254839713a613ca039cba9176200a4559845b0fa500a60398029046205b45d48457175602b457c80b707c62ebc05e82f7202227d424c85a285ef3bbc6c185190a3e057c33382f687c7115c5d5802907c60e541c9867a87c700040148073087a28d453886890d7e02b457c84f51b062cdc76b8852815b115c5d58231176200a403984f5000210d405c8b1d07c602b45d783930cf61a2435f8479176610f42868a35166e3b5c53840ad87c627d421a8457175605b45d4894d015a102c7428bb6886b00a42bb8b1d086a12e44fa803101a912e659b816d175200a403984f509be1a2435f8ed71bb229c221ac16d175208c401480730002253421a8bb30a1e05542868baf017a35744fa8499015a29c42058cfd146a2edc70b9031132212e441a45a3a44a29c22bbc577176610d611884348aef05b411880291d3211ac06c44df804637e2251c47b176105b60b68bab08af08c43408bb08677108c8da8fb107ae29c4045842e82db24840b68389175d05b622b8a71003a05b419d807309ea12641eb83db175a108463c84a323d9134e5128d5e89470004204840b17662edc26f85d7070d12667d3868b0e461a2435f8085005201cc27a842f0812102c2028bb3176e2eb481e873f163a2e7476b80f3166d115e0148f5b175e0e3c4fa809109321c743438e4b16c2349c22b416d805201cc27a8001016e02e457c8b1d028605b45388a351eb609d45d7449980523d6c5d78001146a01cc27a8091016909d61f88bad080a0e3c1c689f5176a024405a87190e8e08fc2e784a282db02dc57c80b9163a050c1188bb100e613d4000894d071e0e244fa8baf010a3e9c0b68683022a2cdc23c8bb302aa109c7428081176e08fc724423180e600a413740ad805201cc27a80bd0fe236643bf402980e613d4088802914e200dc0938121166e2c7409d8275175208c45d7809502d61af434387f1015a27d2118c275175200a45388127166e048458e813b00e6044427a823113ea008c1e0c08d1aa605aa118c39500e62eac21e83ab176200a4538812d006e01cc4a682311bea142c17cc477176508c64a68477176608c41d68a9884eb00a45388127166e048458e813b022201cc13a838905f20eee1d089f485f313d4046816b0d7a1afc34382f91c962d8217cc8e107ea253454d822104622e745cd90dd1ce909d60148a71024e2cdc0908b1d0276044403984f5175e02540b586c30e4609d45d58407086509d6490802914e2049c59b8121163a04ec03984f502222ebc04a816b0d861c8c35e8687008a392c5b080b5050a115a05ac3d707e20be4217402980e6044427a802917520f8c4fa8275166e02d45d782dd810a3e9c35a868917661afc8c940b5816a2c7413a8b3707c627d40148ba900e60b741ce8bb085bb021408884f500023e9c34286890d1e1afc0b5919d027e2ecc5d3841d1cfa38fc15bcb9b065e2e7205ac275166e0f8c4fa807309ea02d476b427587c600a45d4811100e6047458e886b04ea14342888435176509d64fa84f502da2eba0c5c1430d5e1d1c795823f05ba0aa41798ba682db050c00e808504523e9c1eb83db0d061a2c5d686af0e46) (ReplayFast.packedGroup 6 0x1c040d7835880d3108c0148ab300122c7405980c914e22ec4000810f1752060c03480671632044400889f51c26295c1ea86a500d6125c714418380522acc0878ba90056108c0048b1d0166032453880010416060c008802f00720f544fa8b61092e39dc59b8a43047e07ec5cd818f03e61b34343800b0fe2011c19a8baf02722eaa0c1c10f175200a45598009163a02cc0648a711762000403281111c261a940a2c5c1059e04442528423163a00a4000894d148e4a4c52181550a1e07ec5cd8e45174e38f4328910d2695043e2528423001203245388029000225347ae803b067a3aac167846d148e4a4c1bd8a4302aa143c7c4936709e103162868444801303245388001028a2ecc21184a902b602040048111207a0434009800d018a01940318ebb07e607e41638e3d04b23e2496c4009821e2ebc5d880c914e205145d9842309523ec45d480291566116c015815b000202040c18af90162384c35286ad0d921c1423d8bab18f20f5c1a98009037e44f408f8b3709fe20120dfc23f055208140fb8b9a830705145d980bf817e36120b6c7030e3a38ea0a2c10f175e03245388bb109ee05140b6811f166e050404a816b25121b0a0b6c145019229c41de810f175e04a45d8802915663a8c0a6c3f1175211cc22d8812828b032453883bd021e2ebc0948bb109ee10240148ab302223a8c1eb83f1175200ac22d8145085e1c74381872f06b2481c2454145821e2ebc5d88111077a04a404a8b37030610c2094c9f50122013a087c0c914e20ef4000894d07de043c5d9812902223a8c80e89f5009e023c0468b9d166e170418e822b0a2a4112094c1290956253400080c914e2043c5d983ef176205145e8814f1d463d6c59b89f515a22ea20a2c12900523b8c4a68001019229c40878bb307de10645d883bd15661b5c0a28ea300ca40747ad90b113ea013c0068ba916fe023c084845b102a2e7416385c1211a3d420a2c129129a00040648a71021e2ecc1f78bb1077a047c3998b37028205140a689f5011a013a0a6c23f005e2c6400c820b03f6063456a8b9b03e61e4421a4145868615d2094c94d00020324538810f17660fbc5d88c790ae9043e1f784a902b640648cb8015002214d4092810f00ce170475e850b26ce34d2064cbb100522acc025802501922cdc043811902da001c5d98129163a12a41f58ba908b6051457c8be309ea28f20a2c4a909721a9a094c0c9166e05b45d98029156604640038bb1016604ec17b815f028a1aa4709812917521aec1f586b122fd051635e845681932ec40148ab3037e27d40428fa701922c7408b8a57028a001c1f18ba8819306fc1de814d176612a464783bd037e05345d98bb101922eac00381110d4e15aa064c3bd037e05345d981550002290c21189f500520d0c0f88b1d09520d1c003811118b2042c086800d018a081490a80c883e30d0c0148ab3022e168a0dfc1bf072a06fc1c7842100962ec40148ab3000e044408b8b1d03062be423c8bb31f4212a499c8c8c837f2eac5d88029156606fc1d083ad1752116c17c8e6d191611cc3ea92071ca61f3a0dfcbab176200a455980070222045c58e856b03071a9c64a8edf190d05b61de814d00522acc5d88119000e054623b82ae829b27d4042804e82730fbc1c98395176a27d40478b9d050a279a08dc427068631e41eb80291566000471a811b016e056c0aa81610d761ae43618b1d166e2e9c3478723022612647228baf17361694217840b176d046e298808109d613cc7918f2524b9013e5d88bad00522acc4fa801f009e16245d740ef80522acc0a8815703e22cda027cbb113ea000420c804f088a10640148ab3003e00044a683d707de0fb4538804704521a0c0888119022e1bbc59b8b1d08f2415c8228af9047e0bfc18e830b1d3a2e745d382a90e7e05341718643176d013e21e804e818744bc257404f93ea013c1cf88df14de0e241428bab14e205b409c8b1c809f13d45d880291566007c5d4847308b6011c344873108ee122c5d58393176a394c453400780522acc1b1802915660094003804f13ea3e9c34281c1019e11646cb820b04520f5c0618041037e151c0778b9d041e35e45cd40ef8b7a00048b540c38416012c00087cd1e824c7a027c007071e2ebc5d58007006a030c5d8804f067a046c6428b36809f030c5d7808b00522acc0128bad07b6013c34886a9019e00a45598025175e2ec45d683db0116013c34b8723080a120c21740c3975e00a455980250a3227d40618bad07b608a2061c51913ea12040038baf011600a4559802500960e2c5d588210452365c34186850d160f5c10586af03821c8c067845905ba2cdc0c1833b176611fc57c8d7f1e22004c6e680c3163a051c07784af0552144219dc0290116012c1c58bab10421a2c3918407067a142419d8a3d0aed060e1f383e907162eac240894f03061d9a16ecbaf00522acc012822907d2001c1a784d905ba2ecc27a8a3d0e523dd458e4519874a001e5d78ba91cca27d40148ab3004a001c5d885190c890d8e05880b306c5001e71286910d52022c22d8e13000e014a2d1c029156600947d3822907ae31e480c8577892e051458e411b880e00a4559802502360f6c5d683d7011613fc7f6871f0d7e05ac76b8141163a40645d94519880e0f9408d41838116101c219877b08fe2cdc57c8d7f017e))) (q (q (ReplayFast.packedGroup 6 0x10340148ab300022ea4005841d07560ea44fa8bb5011a2e846c88ba30d0618bc3a3823f0102056c0af8b1d15f2044c16b400b975200245d6804f17562ebc04a83d900160ebc4fa87f116c61a2a005cba900122eb45d783d9012a2eac5da800b163a056c681871d0e361c2c3898dfb20162e8c24b9130801700245d68baf07b202540148ab3005610344a78113000e29c4005806316c214f4593400b822604ec05983d9012a00ac19c871d0e361c7c381800b0d621afc1aa852501e2112c29d816b09fa319a031c009175a0f64000923318be2e745db825b1a95013e0048bad07162ea41c88baf012a0e644fa87f1004f1a2c39191f0801300a45598009004e2cdc0318a710232001c1c8806314e2009c59b802915660464003804f175200ac004841307ae0eac11489f480c7009c59b80711766050403383ef175e01c4039811100ce0fbc5d78027166e01c45d984fb0812018c5d5809507ae00242178399066627d2038c0631756009c59b806707de2ebc04a800900522acc0388399072e470c58e89f51cee125c08d84f513a613a2039c027166e02545d9807309f605aa038c15b0159018e0138b3700c62c7409d80c900e2019c1f78baf07ae000407f823f010205840798ba681ff101c62e40638192019c1f98009129a018c092863f0a0e28f2031c071000203240ad8081095240f489e800d00c6040c17784f28193019c1f78baf004e2cdc04a802915662ecc039814109f605ac08980bd163901c603383ef175e009c59b809500522acc21183c7176601cc0a084fb02d604440898b1d08fe41ec57c4067804e2cdc0388baf012a019c21180c880cf03fc0138b37001200a45598067175631e47d0849707322c7473b89f480cf03fc004894d00ce27d47518b19059e043c2839292821f019c4fa8b191d4603fc0138029147a291a033c071175e101c0278ba9066a03fc2648027166e02540148ab300560ef44a787f117421a0c357806709ea13f451e8b1d016604ec08980f10ce6438c2258527198d019e0388baf009e2ea43f886890d7e101c07f8027166e025400480291566000405b8081047e043c58e8a3d0952406428384f3002a00441a5936726a23af4033410f8276044c83240ff804e2cdc0388baf012a03265d9814109f601cc0b581111d460f0a039c04f1752002435e86870fe227d4322804f17521af434387f113ea2ecc0138b37001200a405e847f00a3014457c4071804e2cdc00483910825009e004800100e229c4013841907de0ada013c04f175200045d7802713ea02443f8868300e62eac21080c90102290c82b815317662c745d38409190203ce12988f1049503260048baf004e01cc5d58421072e377c57c804f175227d43f8868700f62ebc4fa8091000203245d3814911be03cc6d89259173503267a588de80e706842038009009e2ea401389f50fe21a1c048800108fe2ecc2848a3d14862c7411f81430d39009e0138071805200240278ab300e22c7408b8007075627d45d4802b04520f5c269407180123a8457c8071176601cc064847f175503261c8800880e700247508af900e22ecc0a58001175e001c045811108fe10245d5842120ae0e641cb823f19fe19ea027c00900522acc0278a7107162eac03980070232045c59b8b1d1d422be423f8071176501ce1ce8008809f0cf40048029156600041f8803b00ca044402789f5003e0e745d78091008e1a140e080c906f6116403940c980120e8c00083f11eba44d40ce80ff019200241d1839d175e013c1c58bab13ea02440018759080e2ed401d800107e20194211842517661ccc5db8ba30afe234c2e540ff80120e8c00083f11eba44d40ce80291566013c4fa801f073a2ebc04880470d0600ec0328fb10e6603fc0a240c980120e8c1ce8baf009e0e2c5d589f50122000c38e84071b4d01ce1b180ce809f0e94004c04f021e0024034c38f175100260398111021e0d0c210804f00122c740348bb3028e00a455980b3019229c45d88e130d4a1abc078849707aa0fbc5d78abf030501ce08780c914e2013c01780691766002458e8bb100522acc000806507de0fc42398baf175213dc22d8129091611e4305807315f2203c6438113166d04a60148ab301661cb40e08e130226060a087c069176601ae2ba8bb0809f01a45d980c914e22ec41de804f02522ebc09c857480d300a45598009163a02cc0648a71176200044a6806907de0fc41f98baf175201ac030810f13ea02440a68316821f01a40648a7107e22ea41f78baf07ae2ec40148ab3021e2eac3f087030e3a38ec0c1cddb166d043e03480c914e201ac030802915662ec41f88ba908b600ac1f983d700122c74059810f16c2060c70986ad07361c145da853d06b1060e0148ab3000225340a6c11318ee2cda087c069019229c4035806100522acc5d883f108e6002458e8001129a385c1cd810f02262cdc0aa850f1d2a48ea087c0c914e201a4035806100522acc0a68bb080d700a45598bb1019229c403483f11752116c01583ef175e0f5c0048b1d0166000403580630222384c356870506b214e40dc8029019229c403483f1175200045598009163a02cc1eb83ef175e01ac03181111762384c35586890fe227d4015845b0d5a1c143f08bab06b22d8429e839b176901ae0148ab31762116c015802f007227d45b087f10d0a) (ReplayFast.packedGroup 6 0xe54002c003166e377c5d58003166e000457c800508fe11ec5d98bb11bae04446838a710756001a002c02713ea001457c8bab08fe11ec5d98bb100522acc00f8009175a2eac206800b175e0244793804680172eac0018b3700122eb4647800b092e0fd44d68a71156e1c52013c029156627d400f800515f200245d68bab0672000c59b8ba908fe2ecc23d8bb1004e2ebc6478497135a1c54385870315220d542c584bc804f00245d680258fe20244013400b80062cdc28480010881001657c8bab00062cdc00083d7000a2ebc23f8bb3083a0312002c3d700122eb45d58003166e0f6c1ec8a71175200ec78f8f0102222c74002809113ea0e94251400580522acc0588009175a2eac2068003166e11fc23d8bb3176205541d289f5003e011c136818b0d05000e002800b175e13ec04a8009175a103c0148ab300062eac0128ba900560cdc1ec8a63085e27d438e83990e0646645d8402580062eac005804f14e200145d784fb028200a45598001071e27d4012827500c5000e00280511752000c0f7405180122eb4002800b175e13ec531805113e9000e005804f14e200145d784fb012a050400083a50746000c35e871d015a05aa031c1111d55002e002814100122eb40148ab300162ea4015806300ca0eac1c889f5175602340238687197901965d88009175a002c5d48005081e0504031806702a227d2031c00500c601944fa4051800a00a423b80bd08fe01445d84065872a0eac035406380da08fc0058ba900122eb4002840f00d22eac5d0847708fe2ec457c83a900c601945da8b9d04ba2e8a034c0010722106c5d8847915f20204032c009175a055c8d580ee80c700041228247174e37ac5db400b8016018c58e806502ae0eec0048bad000a103c0a080291566000400f808d008e1a0c34486fd09de1afc11f816b0102106c5d5833909960f12032c00515f211fc1b24063800a00245d680291566126c73b83ba804b007c1e0400b80522acc08881191eb629c2002c009175a0014206840517562ebc00583891751002e5d9800b00122eb40028405175e10445db8bb100522acc01289f5003e37e434486bf0d0a1c0434186c900de100c000845b066e0d4c1eb83df077e29c473b8b1d02b640c4040825d173610d45ce81111e2a42c45b0402580122eb4002840d175610140394005800a2edc0318ba7027e002c5d88bb300522acc000806513ea007c0468df9017e1a14344824504961a3c35f8b9d2062009405b815b14e213fc58e821b175e044c52b88e1175101960028bb700c62e9c0058bb1176600245d68029156600040348065048a092c5ce9031172e056c5b08b1d0166044c05a83ad07422ed45d4853d066e384c1ab87050d5902d60148ab3176600145db800100c62e9c0348065049640c40ad8b1d022602cc0af8af9027e002c5d88baf157e11ec2628ba880d32ecc215800b176205940148ab3129a02540438093175e29c45ce802f04ba0eb46fa815b176a39e41d08f5716c215645d48f510a7a3bdc22d87ce80cb2ecc0028bb70856018c5d3813f00162ec40148ab300021a7434d87470e061a3c35c802514e200bc03481110226019458e83d702b6020412d8b9d060205bc27f8baf072a0e845d587e1175101a609f869b0d1e1d1c35c802514e21a7438182311c3a2e745d783ad07422ed40348ba8804b04fc0148ab30232013c754823102d2082c5ce82ff140100160318ba7027e00a45598253000a2ea405a8a71004a021c02780bf077502d60318ba704a604fc0148ab3016a27d400f808d017f33fc6fc40b5800a2ea40318ba704a6002c5d880d7027e000404a84ff153e342c39180ad822202d47554073872a2eba002c00b1762018c5d3813f04a6019c4fa8005012a021c0498baf14e22e741d68bb500d21bfc383922d055d01a60048bad066e00a4559845b00560d5c1a9853d07ae0a145b0400580122eb409f825300ce27d419b80291566116c015869d0d363acc35487031a4a1ae41a983d707be29c40178ea31632044410582311c262e740028f4f24f22e6a033c08d19fe137a031cbb300020584031841d1e4a2e6c0338ba900d227d404684df0d0e38f45db8e4d027604f458e80bf15f101a65d9800100d238f45db407181662c72034c067176605840008063083a3c941d68b9b049a2ea45da82af245a157c386406780c60eec04680291566007c5d981610002018c20e8f25173637e4342868f00ce29c408c804d065e082c5ce82591d15019e34186c90d0e02340b08001083a3c945cd82d311c238f47738e3f04162edc11f8b9d1c9a07d478a813b0ec1018e0058bb100522acc5d784ff00c627d400f91ec80c7002c5d88baf012a00245d680291566018c5d5806717520f640b6806880cf002c5d88baf00022ecc71e8bb7012a018c5d58009175a0ce4033820880d30f643f040679e261c2c38e8fec80c700245d6882300d1002e0058bb2809f00a45598119000d002e031800b00522acc0318ba9005600245d6804f17560ce420684f50a0a124c5d7809507b2298c21789f50e3a0ebc3858703176a37ec1f0835480c700245d6804f17560ce42068029156600041ce83a507462ebc4fa8bb5012a007c02380030d061acc383837f174638f45d3813f24b649645cd903102b6057c58e8af90226379c37489a8801700245d6804f1756)) (q (ReplayFast.packedGroup 6 0x2ce2114c22904562cd40f08b3e8457075c0e98b4284532cac59481db1665086e66a82db1f9e074c14b42098a562ac481786e519e907de07e89f3234e37942df91130c9e16aa0fac04919f63f6c15141f186ce12ec239843d26023fca0f7c2cf2525071608c8e5a838333143b7828d0a5a183a0dfc2b508e506863a487510a4506062ec8181029106762da84bf1a5d062e2499132830717bc88541818cd20712037c66b00dd0146167805082ff318c1274175a04644220b6c36d219905ae167883882d31804650416386424d820adc66f2575055e2f7909482a311844e9414f8a6a0e020a6c4930f15052e47782db1105052606384cc828b14ac2de801106f241649828d371e7a4d4c0a1c07f07a901c61b3843d1ee212340388bc9089a33f4689880682733bbc8738ee0824747ac146406f8cca19b43c7400b999244746fa8e968013002426e866725310026004800b09264a5a012c553003d002600491bb02450026005916d252e0ea403782a10002002c8b68009252e1374333814322fa0e741d58391004a394c0a2815902922fc4523813882932b3456589b515862b1455083f925b905160b180fb17e22a5414a8ac08287002c8b68c610bba048e26e86670cc201bc78c85f1237a3c342f790bf1562007c26e81448013002c94b826f0cce00242f885e70c0646f4091906700de199c2de9293003d0026005916d0012050c5178c6082871374333865f00de050c0ac81011721050e33384dd0cbe01bc85d8e230012002c8b684dd09621b5c22685f50cce197c94b8ad924f63cb489c8ed31ade0b3c2ab813980de1374830801e801713743338139028605ec08e91bd096217c400485ed0015050e26e813915b201bc3338143218631942f89116828713743338f43028617c425691bd0292145c52f91a505de4d9c330414984de04e20a1c1391612036209cc4dd0cce052480d86610be246f40a793670292137480d85f10cce12b48e19099028604e4037807702f602a405082a10d820f4c8158599039e0ed491387cc8293050c09c806f09ba199c0a48a5f0136388c249806f246a007a0a4c15300de13740a486a304ce10941799037030105260a1806f1e3217c42f791bd1e1a2ac426e806f217e007a09cc06f027236847a54139814e1374333901b0cc217c412d84ad084a04e20a1c06f09ba199c0a180a7029238bc1638f3b0cc2096c9848afb0271052613d8e80828701bc26e8667028612c425685f10cbe3c34718414389ba050c0a2c06f0cce198478c85f1237a3c348ca414389ba199c21285a50bba05d42cd813914be02a4050809b0926009433384dd14be020c360806f0542050c0d48f5900020514246879e828b2a54565814b00862b1c55c8abb159610241078d0c828701bc1508143091a209c44a8aba828714ac1198ff1000204ec2468826827734b455d413989ba415c3519307237901be26e866700de04e40bb917502fe02042ee8660827301bc26e866722da04e409d8660827345b422184dd00de45bc84c8af722da04e412d8e8a8277110c8b7406f82721374826866700fe01e403e813b22da106421c8a07083e01bc746413b80fa1374826817d07a23a3209cc4dd209a199c09d8139028612b41e884dd0cce413409d8139028612b416592930bce197c0048f191bde45d42d2827922da027c669413989ba409c09d80fb02720bac63041438be21154964865e8277199c8de85eb024104e63338e97140e4602095d367256d04a61cb858482430b2c9494119823212443fc4113a40e044c3f7411b9dba06a208ccb770902044e03490771ee6069c0658fe4821f109c99140ff8fce21943e1863081ef1f8c3d887c7097e4c5a079cf8b089a3b84032918c810b299c046808514d211fc52c40f19e0e154a077c1d71335035e5368a7703aa269a067d0c7107903267e58b80818b131c2dc8752818733cc6bc9020817f33cc1ea40bda5fe283205bcba3243102d60d781ab109502ce1729220815b24244748918812b34fc897847080e734fc89780f680e312347798fa280df49a441685f109b501b687081a880d7272c3d7406986da4782032c0370172048406a4063838e0002003cda9000d014602d8238809f28640ec8be48053462450c40278b824ad2012cf1123b6030a00fc1b9003e21241538024803f009c8b3801e804f007c0dc8d55053e163c012c27d1986280a00fc27d112a06e40d882a716dd002e0ba800989ba3c64133901a800f19a413f916f22b900164c5920b1cfd000e2298b5b16b100060018b37004a0f5c0008ba9000a0e245d78009175a0f6c5388f1f0076001c4fa80291566007c04880470d0a07040888f01163a02cc067868b0e4610140058bb1090610ca012c00713ea00a4559801f000a00045d48389175e0244023868b0e4600248dc8bac8003002c5d880291566001c4fa801f000a000c59b8009175a253422d8675175e106c1c98bb503c62d8400086851f4e19ec53888df025639ec1428de107ed00060148ab300162ec422d800713ea00245d68337000a007c33a8baf07262ed40f18b6100062cdc000870103820d4c1eb83df14e242c4088811f00e2384a005c00713ea00140048bad07220e2c5d780251751001e002838f00162ec40038baf00122eb40148ab3175200ac19b83d908b60d4c37f86fd1f8d002e1cc8004800f) (ReplayFast.packedGroup 6 0x43475587d90f66270c5b2899503be296a06fc66d0c3643c430281cd1c6611b206bc2850c0a15cc30d40439c8600d44f1838d138100d633689c5071e0e841d380352012310c4718c8500ee028c0e78229039e001c0058b9f00861f9c27c8802800b001c126866d0bfa3f6c3019099217e43dc9a4830d18c600144e083a7049a001c84c830d0cda180c9a48fdb217e318c2fe90f7000a2704043c473008b00c40df404395de2bcc23f8b8a800b043c2b78004800f0934005866d0bfa001c22684e91952010c1868ccf02423942021c00b000e113487d84e90cda17c430d804319ee07240228e3308e5010e0058007089a13a433685f10c3632a422784510bfa021c0908042810f19b415b91db008a270468b8472808b476c33683a7071a09ec4e040438372364c2a68472800f093402191db001619b456f846d148a03547198007149a2fb4022846d18860adc0e689c11a2e1eb47ed911e808b293425985fd061a399c2cd8d9d199e4432003c46d1c6611ac8ed800b0cda32642748ca90c3640242c18c43071a073452680071381010e74c8adf213611b2005c66d0bfa062c005803b824206e2005c045031606b4021866d0342146c28f824d0306310427a85fd0016161c30b86d30076021c4e0816302de0484126831904d6021417f8d9d1b4a3bbc06c8111026639a480c801b01ae2e7c0b8812281af2e7c0888a61165a27647318b2e810f19b406b816e807719b40d0851f08863104042803b04de48a40e6403b849a002c30b8587008a062c0d680430cda068428d851f10a2060c62084f5010a17f417f89c104d60c64733816301ea16cc6fa822d18f6006c01b92b9022204c45cf90190b620a3409185210dbe05c43a6853f0455002e022818b035a010c33681a10a3e110c1268183188202142fe861b1bee17c401d846d06de035c4e08087061a002c51a40d784de38cc0e6408793c2037c06b808713320774535408783c603ba01dc66d030602141bd93150076021a022c18b008619b40d0851f0886060c62080850bfa011468393011c020eb424791610242467c0f4418b8cda068428f84430316475c0e2ce010aa9062e33681a1154a238c2cb818b035a147c221824d188202142fe8df71eba07145f68f2d2046153c8b090bd060e399c3d989f713ca2d920e2c597203d06b6021866d0342147c2218011009206b42cb835f076d06b633681a10a3e110c12680110092310400b81cd0086060c2fe8ca31382399c6fa81ad06ba424c04341ad802219b40d0851f0886093402481830086310400b81cd194627042fe8e671bea05bc52281c5212505be336818308e6021e8b0808682c719b40d0851f0886146c12684e302c6001a043cb9f0359010e33681a10a3e093462084f50bfa0bfc14a828507260e541c4801500220d147b88fbf04f2328c4f189e1061a399c6fa91610f3e010c4db8349010e04fc0b786bd0d0e20844d881d7135d09e633681a10a3e0e2414a8aa519e615520d0c66d049a068418d85970c36092e2de9066834305f4126831f0cda060c62082b50342092c17782e32046073c0e6807f033e2e7c54982791dc61e7a177c1a1056a05f46df866d23ae11cc02281831882021445281e9973e07a2171c24d0cda060c18f81a105422702125c0170022328c0e68c851381068612682b502fa0c6c18f8c4106fa423414285b3052a0044651867d190a092c4f18bc71556161c0e381af03423bfa14acc410cda0a5215ac17d049a0c7c336818318824c045228e330eca07344e089e3056e0e4c76f4295856e0e1c21d8ede850b073c03f91a083d32a4c5e38aab038e07a213dcc4321fd0216336824d010a17f413d88a8835b1e7c54941839bbe476c28d40858cda29340428183037102163368c43149a02141718285049a1b141868b9f1b3a03ac0d68b8716ce0a5457942858cda0b8c6218a4d23660ad40428b9f050a06b63f3828d09061b7c3e787a5035a1f42171c5c30b2e3b92142c2e303561e5455e81e115a6165c14242e38f3e2ab216ec6250cf10b5e8e786c504690ade2138e350b2a1dc215ac08523660362157c0d91a0e357459d4285835606bc4218efd107502168d9808484ff06ac0d7884884b7341c6ae8d4122be04ca042c8e30dce41c422885f90be23bdc77983670cda33ac1b082851c6620d421f87e71a7e06e471981cd04b6032c1578b9f051e350c042425b849a17f418f8c9f1cfe2702042c24d1c660734336861b0b0e34fc2fe808513b6270427c84ff1c6a03861c98b8e810b09ac1868da91b3a09fc0038db104b607ac0f38e7f149613ac3ec8aed173202140e380e1171230dc5c642af837227b46d48d9d000e13ac5cf87d917250aa63368c42854329340dc41e98b1607a20c1c5970306186a142c0d9006236ea13dc31b1be109e68dd81d11e6909d60e890411cde4882137ce6f26c909b64f18e6f162109762e082cd1df1096665192271bed094e2dc884c849b093493b87f4849f39bc3628328849b19b46419277038e000463181d11cde0734362800f002629044fe414d849a093c0a688a906360a72127c24d15c627342cc824f0c7618f4167911d003d093612688ba849f0a8c5f88acc849b09344e685991a6509362fe88ba849726cc99281df03b22a8a122c25b220508fe2cb8cba846309cc422422b8fda071c5728b3d08f6)))) (q (q (q (ReplayFast.packedGroup 6 0xc24690916f0f9a0264757425180121252035c25103520dcc0354251a1b24a5433482511dc63bbc2a78c1b1cd50946128836d1dc1094612884691ca5094686c92950cd2152c2a68c1b1cd63b82127c4cf043509365a089de820f14ac083903a84970b6c37d86e10cfe0c0c14681d3197103360668f6282372b6c2a2811a84870b24419422da6ae06a20dac1b520b606a2115c1b916fd08a62e19014843b10ac32c88c484233c942e08ab1269617a4637420fa0460b5a104c889118907d62cb8369241217bc31041ed8926000c8a641e980d234a20e2c36923c2070e30781ad8eda1b6c855806c834b2aa41ea41a18342084410a895c834324dc1078938833f28dc0c041998c061fe20c5c2cb0301060e4738dc1109106063018171854605c4334824a82e319a4303824f0656180c2cc89cd1bbe23520b7d05f035105ae61685631829049620e937080af002491d403f82323bda012c5e7223a180c3338fa918de419c2f7851d1592147c32984e123b60ff424085ab00ae1004092803f1d9e0e8c8078024824b07b409780ed05621eca02bc12d00ae04941f8808122d2080c07b41638b7e0f244e485a882ab08040c08208827b0b3c11d82391e5a42e2099cedb04020a2416082f10255048e2498002823b17d4228844d089e035485a816b0031043e305801e821b23440fd805509ce130207fc2cf11a24c0c40b40f78b7e0fec200805d19cd03be8e6800081c303540de40df9b0208f206ac0170b8214dc06a40d78b8206f40cc80d583fe021205dc019220e4752045d0d7037902162d590c90b5d01ce5ec8bf906022d12029c637149d011602080330765010e90392f2806b24b431f400b82aa324a003cbf51d1d000e3368c43000500160c9923c800701147ed8007000a002c3fd80030076014c03b911f039e1f9c26787f50fa6071c7814003808a3f6c042800b006a10b4003800300a6010a001c0a1223e000c3f34053a012071201ac0451fb6001400389c5001619b401a805300e6311c589847908f6312461f82b7223e433a039c3a1014a0712029c7f5042e1f9c3e987fb088e120c31284cf1df614042ae87450bc900d601a803b8fea162c3f74035808a00140058085007600d43f687d10f9206bc1a88483172a30ec6519226808b02142c385970085001e0038597010a001c2c380438fea00d63f788a5006900ee3f291bf0fc600d6854874f0dc2265a003c00500160214336861b1fb617c401d804304b2278c0038277008a3d547a890e90832106c3f38035146212b43ec40458cda0934042800b000a00ec021825913c60c7c8ad89eb0fcd00ee336800b010a00ec021c0d7039e0c441dc403b810a002c01d800700863f6c00289e319e62fb46fb83710a9e06540228311205d01164f18cf31bee0ee472791c30fa601e42418f5d14562efc68c899c800f36a4003404380161f9a01dc5c5213900d624187d10fae133c5de40079ea2393a002c2a90086002c01a803b1dde001423980d3049a32141878173209213a4235844f023a3cbc0428a49063e19b460d85b30be2186c06582cd00e62da402289c107260e1c20187d9000e06ac07f404581ae4ccc0e740438cda310c002803b08e6034c8d888e30cda306c2d980cb1dde00d4005808504de2a1c5cf80fe807700ec126804318c619b48e7861718860d7482081cd039e067c03f92e11e69010e126803b074e185c2c3834f006a001416680730016021433685fd071a270460d831f061a16cc2a488ab01a6119c1ae8e5b0346444c5cf854301ed00ee01a8005059a0934336861b21e217cc2f7860520ce11b456f803b1a0e40246ad8d5d06ba3f546b7826f115e07d415c81a4807702140058005006a19b430d860511c643c423680d101960b3456f8fdb00e60d7401d83890086278c13681c3239e09d4737811d02e62924119910d1d0e2c3402282910db21b8c14d87d9172611ec5c64045835602d416f882a8087001433690f115be0b3430d90670bde17cc01a800b010a037c05584451b5222bc10e81a48077001433682cd0c36419c30285ef0be600d472783b900fe01e400c80d7034a3ecc4f14035800a0b3433682a1006a11ac2a7854d20ce186a01ac2a1000a19b42f8861b0a96306a003c00508e60934166807308b200d401d8007145a2f140ec8bf2800f0444003808b1d1e0c3c08e80530d1a2b8419b874717de090c5e0403b94ea26940ec8a7c806b28845dd81d917d1001e04582b300a60cdc5a84005800a19b42fe8007006a153401d4035800a001c33690f108da38cc3b2875d0a9e4272003c00511c61d942394005800e0944005866d05fe001401a87d908e634fc5228045008602ec4718b9e81772bd45c98b89166227bc23d808d027a008c5c682ab188603846fb4043849a38cc5228d3f001619b418f931d193e07246218387138100d6002800b010a093400382510bfa010c18c830d06de00d406580d51cce02ec05c85b3057e219c25a8c9c806b00d4336824d010a010c06f831f06de480c0038251000a0aa4471800b01de224c07687d9069e12d40878737021a1b7c3a6849f0fb615043ee410f998a04364cb87ee81df1e6c3d087990f3a1894225867881bf310c3624043806a0014126800704a219b4721804301be185c621866d01ae002c04285fd19da073c737827508ce01dc03d931d161a) (ReplayFast.packedGroup 6 0x4c608580cd00d60664117806c819b179c085806b0332015c0948667001206041058c6f0262481c9668d65090a067c44080cd1001067e242920707ae18447688d450ed61ffc2dd86e319961b2458d91868317413c0c1c213199506062f3810b0012199c094819900d6481c24290b30302189c6b291a7103106060cc8129090a179c085806b0c0e00243339207030218443bb86fb0ed61b8c3b686eb209e062c8d38183041a0b546688846831704a40cc84850c06481c438418390c612dc2db8ebe8303015c3de406b833204a4242806b033105de1648dec829b055c0e141298252181c0a6806d02e3069c4658d28829b180c4664129821600243018607029a23fc45e8129119105360a68c070c0e180c8cd414da40e4b3c02b920710fa18448278f730eda1ddc37586fb029a21740988afc829b353416a820d10220ab441d410b8332053490388c70332042c0adc1ad0c210536223821702160664903814d02ee05c40858199042e180c903814d02b6181c46c887111ee3ae45d2886e82e3085c08581990c221db42f7817082ef3b3402b872708ba0d3c44681a923c2069c83b415b8bde11240ad86110eda05c62de817082b71124308876d0e4e1cd422e88e70c4e351445883dd18a105360cc92070216085c2df814d0892056c308876d0eea1c9c39a874508ba0d3c24e88e682b7085c0858199240e053422486110eda1b6c393845d069e056a0a6c5bf0bde05342238ecd02e31b6c393845d20f20a320a6c14d11b1056e2df85ef21d504c62f785f3026105362f785f113fe194c76a41319d76195475e41298cf218ac7b7410b8c0648ea02cd0df17b9009e2ed8a291016009a02bc059252a016402b806c81374dd47fe881a80af0164295805702ae2e0a02fc88f1fad015e02f80590bfe015c33481a9013616f429593531bc62aa464d859d260902765f688eb05fa3de204dc05f1ae2353a02fc059013606a46798059013606a42f780570216017c0788d792609017e04e8059013606a402f80570c160a8c09491051e7e4c12094c669064e0cc432b8cc0821716f402c409d80b216f402f817700b2026c0d4817d0be6015c3348cf317da042c65993051e7a065413082eb0251026e02c805f0bde37a404d83690b86155c8018a3e8137017c02c85c31bd217bc305809b013a155c51f82a3205902761b48058813719a417582ed0cae4bd202fc13100b2015c0368f49232a053402c860700da2fb40ad80e700ae04c47a4919526ce17bc679930502ae195432985bd26a6470c305805f05460c9c055809d0802153454b405f80b2181c036815b00ae04c47a4919526ce33cc98285dd2046017c2f8860b1b5e430418d809b22ee05c4114849482b70164303805700da33cc0988f49260a46545f6902300be17c43058d9d029a056c18d8dbf02e2125486b909682e340a462b8d7482b7016402b813100da3d248ca8d9d0caa09420abc5872215053632a860b02e104c602c85f30cd20b141748cb300da2fb4763819e80bf017c02c8de902432e0c0d4405f80b237a40d485bd0bde015c2c391e101e235e48a040598cd20164166805f02e60bb46b8832a80bf0164305805f05460c4a02fcd2300be016402b86690b82048412a832d2302176c514865d0253055c33041218c160a8c02c8179059a19a419482770242020202fc0590cd2017c0bc812122dd017e02c866900be048603c81ef26ce179c2f4865b0846009a084d0250209017e8c085d300b3481c02b87df0c4e19a409080590bb61774094810900be481c5bf889b233e069c5b6410980ae481c0908059025217742ed86691d4a017c967806a80bf10f4922815a80b30484903810900ae19a402c82cb1d4a170456a80d9259e01ac80389fb00be37b49a38d2b14f2006202cc059024104a63ef860b090212345f88f63118d016608480570cd2348c2df81310c0e016409485de8263053406c848d03e1048608480570cd236d49038057103a1f7c3138669030204c43008121265504c630589cd0261060630589cd1a8d04c6305804317e23f62084c4c3240e348c648818280b3178472c405782120b2c02b80090cd2481c02c806b0dba4bca035cb7f034e413a02cc0570012481c03581090596139c27286690b8e4c4483392f32302413c0d38ddd047a01648b78a828213015c0049207030503fe51e9091026101ae03586690212062c03a8c6d00ae04240c0818b1a4605e403a82cd0b82460402a80df01fd062e0c0866922de299433085f1268a4d9a0c0c3d11d8636f2084d20700ae19a403580090212197c1768c6d16fe436c0d3818b233e386c0c0418b8cd201ac084865f05da31b45bf81a700ae002490390db2532182c16585c119d206048df904f0912466c6944181a09e2db4314880910d10426084818b00ae17c476a822a821317c476a8b7f0bde01ac02b82ed0caa060485b8ab10211060633486551bfa015c2f88ed516fe069c0049207043e167c67492f3209d04260dd810880d70ba4162860b0546060450f4057839619a42ff825918d6153c8f0806b0c16015c2a58009092a182c962425980d61e7c035860b00ae072c0d390a2839706a41b481ca84a3182c57b41cb8bfe06a433485c300d6182c02b85570bea17bc297852918e2094412c865f23b635c40d485c30aae17bc33485290a5e072c5824259860e)) (q (ReplayFast.packedGroup 6 0x41e4ad898881ff00d40ee81db121903ee319826702c24d7c10e40f18bfa180447a40d5806a17fc31d86390193064c8e780bba5b206e2047c5fd0546023c4bb8041006a17fc31d86010c7206e46518ea706f60fd406f408f806a17fc2fe8967121e02ec4c185990726156c4bc808f03b20002047c03512ce023c5878985082a2e8205dc03503ca259a04dcd23036101ae0118021127900d631d86330c0218e404d806b01b202ec18f879f006902ee0538d8c80d7026c03580c9017604442fe82a71ed2035449391ef211607546a8800081ab17f42c387f926de365a064c5fd0c020c7c06a40bb8c761a7c1d7839b1aba341c09a8f11125e17fc5cf409b813603c431d860123de226204dc60101b218ec31985fd0c72026c1518034813718043cf406b8bfa02ec6bb80bb013617f4300806b019203560be90d1245502ee05d80fb013617fc2f4863901fa260c79b808101aa274205dc0fb0bfa357c07f82a300fa01ec30080090bfe18ec319832b02c2056403580bb1f2a44ec21e810881ff0c7c0b9806a81fb17f415140fb8bfa1fe206ac09b0c6617f430083852196107c45a9262813701d403c80d5013603c62ff8b9f01af17f4151893a81ab028c2fe826b0bfe18041538f6913061fe4004858f03c61fcc86a87bc819b16044e640c98bd218e479b8282817718ec31985eb065605840ac8981095e17fc2fe8aea813b3374082409b8bfe46040dc406b8bfe18ec31985fd0c0218e406c806a809b0454026406b97e200d202ac2c702a900960648b8480130094004805502b601b40d3810680ab4204012c009004a014e9038648804f0a1c9374025804e010c16480570c16009400f827d0bfe0154990826900d6469c02980fd01f2026c0fb8207057235e430c409b8b7a0ddc02e8cdc80a7015c305801f0592026c02988a28137015c305801f0a5638440b7406b80ae009c021860b003e06a40d3802500aa161c69440558b7a14ac2ff82c91ca6407c0788ec116962fb46bc89fd058629742ed81f71f5d010e164811100ae182c10585c105ce1bdc100929b008648d411d8f5f0b32274414f8a7f194640945ea8a8d000209240c88e27142e00cc06b81f70175010e164805500b604cc07e80f90255009e03582cf013a010c2e0809b01aa1ccc066800900ae027401286110eda1b6c07d83d301fe477c086904f034e08ec013805500b63ba49b3837b00324d148e18fc5207e47241da410d8b821ccc33185ab13fa17d402893451e5103fe2e087330b4a07ec0ff86631f760bcc0ac815314a103ee2e08057096212b407d85f5172216a49b3904f01fe0a3a06ac009240e027406692f30c221db436d87750e8a085c264810d0a06059406a828f0196288c03540ff834e032c16c40d5813a0024903809b25e6184410b80cd0eda043427284e701aa4d9c07f40d581aa0202086c869237e1d5207fc009240e027497986110eea1d143b686db0992085c281816500d60b3c2e080ff0b5901ae04e806a81ab481c97986110eda085c0fd919f0eaa21ba066c09b004a16fc1e689bd019a37fc06a85a90bea17dc2f4836b2541035627284e70bba0202066c3cd0b7e49c46b48db326cd027604d8009004a14ac2de809d019a0f349a990e0819b00240d481a70c1648ec827409d8a5617fc1679309018e06d40d481b3102e495c326828b232a3b6451e86131861026e004809b013a033406381a901aa07240d381510217413c083c8c11a5103369038057111a010c766809d008617040668eb70df1033690386eb059e413c0d390af10dd010e0048042813b182c02b801f0a5602742c3860f16ba069c0b7409d8a5617fc04d80251ca6407c79e87b922164c1204dc0250bba026c04e80cd232a080c2ce40cd80ae177404d810f013b01fc2e08ad503f63e249a589cf20da4ab204dc5dd00f6002402b8311013618dc04e8061222a3e5a04ec7df085a0024012857d013a14ac8ca8ed902de0654774875d17da422204ec009240e239c0048627042e02742658742813b085c305809c813701dc004807f0fbe189c18885bf085a177403d860b00ae085c012865d172236d412f8211099246542d683bd01361d0c04ec84f0912466c6a3409b842e230c84f9358804f0b3c11b810d0d41002601380090136199c0f7805715ba4c2430582a51e8d026e333805715ba4c244e84009813600243ef409b8c4e0024012809b019a12dc08385ff0a5602740364107820e015c903886f10924b3c4468d47030634a2083c0cd00ae161c6228107261a481c42492cf111a062c75f4107801200942ff852b013a2ad2066c05710fa217c41f82d5189d026e31380270136033425b9207004e026c99592cf1a89033690388c6813717fc2de817680d7015c087405f907e3b443fe4027a40e2d5402b80270cce017c76582d1001200940368369267243d468a405f80be2dfc0d3914680bf481c5bf81a7004e002402f889f11724cec7be8c3280bf017c013800911421f7c31381c10ea5017e004862c804f009c9038b54804f070c2e080250a56199c03685ff0012161c0ab8107004e06947769292804b042c0cc806b019a017c2f388bb0b7e17bc1b4905f087a4ce46f9802480bf04c4066806b0b7e042c30385ef013612041b4905f00be4ce204dc10b001204a40cc80cd209e18440d3876d156a34dc393834f0135) (ReplayFast.packedGroup 6 0x3cf40a188dc80e314ac2de8e31010a0cf41e78011018634da035c43723fd012e1b491e0806b01c4571402d8a6e004c1038287004e1ed4852400b969e002c01a8e0f005900d601689d10b0e002430385d513a645c401a86350b7e170494c865d16fe311421382f10376064c70d91b7199a3dac2394035805a161c67289d0805b34a40d38b7f1fba032c016803f001100b690388fd001700b401a806b05b6012c7c1809303b609c4005406b9eee012e37c876f0c220a6437a4035805a0b6c30787790f121ddc37d8303048e105c7c1814101263e72016c55b0c162734307876b0dc61282005c647060a0a5c20b85cd02823db2003c601000e17f447a40078016001c2fe83af054625f2005c035005a25bc4c7804b005a263c00580070bfe17a42f385fd239a486a016c0070bfe17a431d8639074a01ac8e8802d037101ae00383a50756023c0058007073201aa047c0071a0e25144c3898d006a25cc31d8639080208f449483e5042a20da025c1e1128100b60ca936a8043341c11e400b81fa001c005802d00960e644c1803512ce001c2ff85e90bce17f44e680210b01012e0168983006a259c003897d11d2076c077893a805b001c2fe8601075e48ec4be400b805a172400386330bfa002c4c183af0a2e13243fc897d0c0200243679266801700d44b3802d12f6025c27a80070bfe17f40058399074a25e44bb840703b610cc000871d239a1c2c49d8dfb0a7a156c04788fa801700d44b3802d000e18cc28f85170142002c132804183b60002016c0070bfe17a42f385fd075a0e544c180cd000e0eb44c1803512ce00868e681e11275001e020804b000e0084016809b012203f448740918c7200d431d85ff03724b640c6800f0472328c81291f503ca07644ab894904822564105855b012225443f886830d9207ca048c5ff0c020e348f3922712a625540308d9f01ba1c3c048892a813700d407e896681231a2c5dc4041804200d42ff8091037206546bd820b1d4e010404d896d121a249404e8968813702440ca8ea7008217fc0dc820b1af6001c010809b03b2255c4918951013b0f946b5409b804202446bd81951d4e010400d85ff0372082c02580070bfa245c4858905122603fc74783e5123a1a5c5f58723122a1e042b7891e8123001c016c02d01220274484409183be2d7a016c035121a00b449c404b800e00d42ff85fd0b32273448e897303b22562003c0350bfe17f40038599139a074448e8973021200d42ff863b0c72064c05d40078bfe02b402581b9000e09fc4844007813602b40258007012217fc0dc80af0ae20422057c5ff037217a42f3857b0746077c0788940812317fc056804b0372001c01083b50ae2024401a802123ea156c05781df128d02be20581df127e2e8449e40ad800e026c2b9891d03be03544a2404b800e026c2ad8021006a17a431d8639009624742b8891f019202bc056823c8193245c1238915080e244c3868dfa8097001c02581df01aa24fa025c021009602442038035004247d42ad80fd174225da048c5fd054625ea025c0350c7618e40579318800f026c01080350c7618e44b9896d0ae625ac0039319006a00842ad809b121a25cc2b9896b0ae225b40258925000e24e42ff85e90bfa18e400f81b1020a0f5c0488969015b479c2d44091812237ec385871d1a05012e01a897312da001c49c85ff0c7617f431c804b047a007c0d8810507ae35ac8e781a0800f00d42ff85fd015e370c00281b912d2006c492820b000d026e01a85ff0c7618e40648035013602b448640af8082370a04dc1e5006a17fc31d863903c20324484408f8bd2180431c8009178648e2010c09b004207940478021006a02b60f189388137008401a890d011e0784484406b8bfe17a42f385fd0af62732010c021075204a2010c5e90c7202b4047802102662502010c09b011e008401a806b127202760ec893480d700d40ef802d83aa252a010c08f0042026c035810702620e7c016809d0336344204ec263073e00d431d8639046a02bc34180d71bf200d42ff85fd0c72077c49981531d6206c404e801e815f098c1cf870701ca02bc4af896108ee0cd44b1837f02c21054630821d12c9039649f893d066a11dc1bf8943082a36e407d8946815f00d40c781df12d625a419a867308f602bc0728930820f026c0478035020d01ae04d808f006a01ac083c393021901ae03583b7011e25142ad80210bce23a421e8dc51a42041c70a8e2b181101ae2ad806a815b106420f85a88137023c4848035121a2d7c0478909006a17fc31d85fd0c7202b421e890f239e08d404d829e815b023c05640218042043c1d4891c821f008401a810f075204aa087c021011e0ea44a24021811e035c08a810f0ab600d40998021121a24744888915073e244c19a81d3121615c448f841506fe1c2c09f8477123504fe01a890d027e19dc483850d11d104fe047813f120e14340564021822a00d401081df12d5008601a8021073e04aa010c10f022a04cc01a83b70042077c4b440218042156c01a833503be07544a5857112ea10541bf870f0d1637e449988e90a1a11dc4b84133806a24640ef896e822b023c1c98114826304c44a2410f811e00d4035810e826300d4095c1df12e501ae2ff85fd0b3100b60358913005a2422094c08f022b00d4087c91d021b25cc084c1df1289))) (q (q (ReplayFast.packedGroup 6 0x22c56a864b0069001e00580070086002c003800900ae182c00f85bd00da02cc08c8090800f002c025806d005616f4164802d05ce14ac0598cf317da02bc07c800700e2081c1028d791efe0dc4630803302f6144c0228b691e71001e17380af20c616f41648369087a28fc82a8d7b000d00ae025806d001616f402987df005612040488c5680a7012c036800b05ce02ca015c0bb0c16002c02582e70c221db4393802b08be125c36d805300da069c2de852b1fe202bc02f80190122154403885930c120ea41d782a30576009c19f813b0001017e05d80cf0b1a4392015c0650176002c02582e70c221db439380530b7a01b42958ff1240e017c7fe83bd069e00ac7188ed9094e36ac6bd8d7921d2100c0198b27133e0f7c1ec80c280cb032c032860b0016012c17380530b7a01b405d852b1fe20b240168671064605e40008e010c2235d43b686db0232071c06740658c16002c02582e700da14ac2de82c919e602040328369026e359c0b183830ce235ec90a40818016125c025806d05ce0b2403882071efd017e0258ffd069e4784307876d0e6a3ad4076804b00da002c17380ae80a7012c036800b05ce36746d4852b0b7a3cdc04080ab1ab23b3c05980bb017e36aa025c00b0176182c025859900a2014c13e8da918f606e400582c9020a2a1c0328019200e0c8418a832501c62cec53740538176002c028860b0b32012c0dc882880a3473c0e68e6f1a11012e10085c10016044405d860b139a166404d860f0ee61b1c02589a300a63e1402880e080a7069c100820b04d609dc11381e703d628241868cad17a9012e30580bb139a481c30787770b32170400582c9041e0a7c7c080ac8017012c005808702da02ec0298b7f034e017c9638d2880bf014c5bf81a700be121485640878016021c0348053180d021e0298b7f034e34a405d805316fe069c460904e80bf02ec029817116fd014e0e2800b8096002c16585c1010e014c005804b0b8202ec903816900322dfc0d38113090e395c472404b809606e404e805f0356481c30580d915560a8c553405f80be027604e804b8f5606ac02581e90011012e05d80d10096031497d40d1a6de1eaa062c6250f5606ac05d8d2903824b1c0628ef4819b3d8442d40c9909a09cc44840bb81762dda061ca7303b229ea05dc5bd1416069c82785bd1ef64562059c101015f0b245278e108123006458a8e5b002e14dc04840ad9116092c47c409d803208aa04dc10104021bdc908873908c60b9204ac2cf1131001e00381f68127001c6354087800e13b2035c00723b1019600391a680c3001c5134055800e31ba01fc007230500de00381a2806b001c64d402d800e18fa013c0070bf5006600c8491000600b48808026805b006424880031f1e17c4799402780321244001829d00321244001802706ce483c0698e4709d23e3c2f888e30e9618841c1859500923a4404e8092804f0064248800306ce009c14e874a804f001c00c920f1f1e17c42fa8a8f007a11442488e33106a0d9c04380032096009c2ca829d1911009e0018a3b053a39cc3e64019803200b424087f900d218343b686db06ce42ac69b40198ff2006402b800a8033009c3fc9207003202b440e881f0fbe189c1b38aeb0c2235143b685b3017500b62e1801906ce11ac77b81bf0bea3e6a013c5bf15c615a401b848d1b76006600c8027005a2ddc3fc402d95c60d9c99c812d0b7e3dc421e848d20fa096c7484027807e0064056803509d200b45758055004d00b60038035015a13a401680cb06ce025483e85c31fce210476e860907060a8c70081970bf6119474890391fba235c997805d960e11ec60a4055815a00d457584e9005a0a8c02a85c703722e045bb81b080ab0d9c04a82a3160e302c17f80d302220e0c02a8049142a008c4d48b4d024e05cc2998cdc804f0bd401340358b7e134401680d301a237941b3803500c2273c167809a806b0d9c2df84d1054a0e0c01680d301a237940358017012a0a0408c8035003e41f41c3889524c100d60659207006a207c7b9403581963f9c08d860f034e41ba016c0d301a20d9c01685bf015d00b606980d1003201844364027854a21645ff4019805a00d400c800706ce16fc1c191a7059211c48a585f508a2017468d806b0486009c70f82e50c9d01761b384710bf216fc1c182c91b2a01746b38437026a03e482b8189040a02ca00cc367005a0344069806506ea3d4c00c83cb06b637941a640af99ce0ffa032c00701a60d9c2df83830592005c0358243040e009c17281f6806b00b4164836715c610f499c80d101ee0194013402d815a0d9c057802d091a2b8c01a8f7124a607f42288834805b16fc01640558b3227341518c2c805b1fe40038367005a3e4c0058d3700d2183c0d3876d0db60a4c065803e805b02bc31b920706ce02b401680c320fa34dc02a8e53036e2c5401c83a92095030e3ef881d11b6207c308876d01771cd440f87e30e8610b41fd83bd21c502be3fc8057015e052400540af8ff216fc057904b0b7e015c1b380bb08d606fc2fa800b1dee00f411640bb80ae02ea057c119015d02ee1d48e53001502be1b3846b08a217d477b85bf006e1c5c68e8e1f0baa3a42056c36701e5027623585f50b8e01841678375013739cc06f4093837209f43ec8b9f0f462dd2048c1950109023e29585bd010a) (ReplayFast.packedGroup 6 0x408c509401f81b2023c613911f00ae021c08e801f00823b6401a81d11aea44440198ff68083036488f842300d2227201ac5ad0b6218d42f7803c803f03640478c27223e015c043811d006a41744bf805500760104614801f016a02fc0ce808c803f004c00f85bf074e16b40e88d74806b036488f805720ba3d540928034811f036404780411852026c06c8c630dca03746ba8e012221026e264810d2506026c7378be68137010461480d9017e026c2e080d903a2048401e85ef0b55048631b81d101360b5c7af8052821b0a14031404180820434615855f0ac2304c8d08000821b161c065863501b246ec0409190808301fc07f81cf00822f7a037c2d30c6e01bc08682bd03a202da08ec0571dd5046e60c864317f1045e063851681cb08c401d40b18162039458640718c6e0aba02fc3871c12017a001c00300e104560018dd08193000c064400783ea001a089c003027904460019114821f000c44b406f80de001a086c0030295042e00191508213000c57f41078006330a082c003225504060018d5681ff000c6d040fd80062dc207dc0030f7503e60018d5e81ef164400340f380063f0a078d0ff000d03be001883081db000c44440e580061e3a071c00310ad0386001857881bf000c41740dd8006470206cc78b000d035e001915281ab32ec00340d380063eda068c623000d033e6448006819b124c00340cb9906001a063c66b000d031630a80068187181400340b5800621ea058c00305e902be0018186811b000c446408780060a0a032c00305f5016e00187be80b3000c3e0405580062242026c595000d012e001827c808b1874003403f8c42001a01ec61f000d00ee00188848073000c720402b859e015409b802d00b63c22011c0032252001a00dc00304110066003866b0a3e1e4c28b40138b7e012a006c007001a2df40098597173d004e6128003001a2df40f081e303ae2f7450891c900010036003800d0b2a32246128013073228440f281dd17ba34f40004013800e16540488013239a47e2009c0070b2a02446519025184a1814000858103ba17d401f8a10801b001c0068013197608fc3c59231204a06e424880af075e30447888f2d018a0cd450880c716062b1c5a4802317ba43fc058808d043200040239223179d004e0068f11000e004c612859719462c0c00c801b08f2308200dc39708fe304200cc007184a165c6118e35182211f406140138006003478890230002076c5ee8d5f22a24c9a006c007010e02d410582c7001a165c3f781af16fa32dc0de8033003600e401e8a11151201146b6400d801a00640098c250bee02d481d803a8033001c00180871642013462080b500ca00642fc926d0015006605a80139db6021a006c007010e2c840268289001a310405a80651f820064005802b08462312006c003002607340438289001a2c8402680b51f8232ac8a981f90506012402c40879642021c026c007000632ec3c580b5015e0ebc1058a11004603145a4808d008e1a1434780c717ba09146e7804d1511031e003878b19760ebc508859521be077c591819316f9031600380030f1632ec1d78a110b2a07b488a8d5717ba437c0ef8f5916f9021e0018579242501960438064816b000c3d191f6813b000c14e409b800606e405a889704fa2dca049d0a11a7643ba021c0030f3e026a001c003000e048c00391b30f9602743e987e701261fbc4c9872b0dc2431c02187aa8127001c3368092808709740034003813a1e7c00380c5088e000c240809d0086085c7b240c5813a1f4a061c7fb0fea0b743f740bf8b2e001a05dc6251a5e1fba059c0071976178c93f80b713421f22049c5bd012502be003848107460ea42b640ad838e2f1a04ec0070922000a04dc18502ce28ca048c0070c0a187431a8c890a523f841c5858102fe41ca047c7e5099e1fda043c4d509961faa033c067168902164e3847b141d02060a7898a80e3162c42a406d800e000c0c2816722a901a602b8a4280cb4174611405f889e11aa02bc07b19c100d600f85bf006a00ac2fa8cee80a74b640c992e88097007c1fd404595122c8408b8ac68087048c0034035803e12c43ef402b89661f7a00fc3cd0fbd006622a87de800f001c3fc400b895e1f7a004c7330fbd001e5bb80190016031c0d481b3034e170400391651a51001e5bb800b0032031c0d481a70176001c831810a800f001c2c6801916ee002c0638120800f00642e08b770a5602ec00580c703523fc4305829f0002002423782210432001c17a920710ae02f45eb8a8103b630042a683ad07362fdc5fd91e917f1006600c80bb240e23dc1a087a9003314ac0a680bb0c1600240368007003233cc3049001011d0066005801920c6085c00f8009000e00ac01a80cd0ebd00d6004800720ea21dc6a3402b801202ec459890104a641d200fc00b0032418c00380bb0b1a4bf477a8069118221cc47685b9097e18a46a240198012182c05d806d034e09f400382f5269e0a7c0008019003e2f5c0ed8d28803f001c05d88791a51006613e82f5112e2f5c0e38856801300ac0048057000e002c3058019006a3e640a2801e806b002400c860b00ae00ac00f85bd0a5601b4034836d034e33cc6bc8139010900ae005800900ae02ec30585c1059e477414f8019041e0474764802b00da0db40d3846b0902413a015c5991962)) (q (ReplayFast.packedGroup 6 0x3640058007000a007c00180bf07260eb40dc827f16f611ec23b8af1119e2e02001c01f0082001c06c80cb007e18dc2f9800306fa11dc00680010022107400d8e8716d6057c013401180160104002816b01922f82006c01f000611dc23d804101b2073c8e58057160d000e01f85f3019618dc31a8041000a005c06c800d019200440e781cd1cde0a148dd8d7d00ae49ac08d8c350006305a008c00d000200440ed8c168023002c003839511bd003601f85ef019618d4005804101b22f648e180810b51002e002804a800f010400280170096001c06880bf0372002c00981af16de03247b7801901dd002e06384c90a2d001e0068011000a012c00580bf000e00741de8b4a8017004400580050372012c00b80d9002606bc5c08b6f00ae047406481cf24e9004e0838fcf01190046002804b050a00441c38cf315320e6c3e640118852109c06c80ed2386001400880bf1695004600f8005002e06e401280df10860b6c27b8bfe801700140dc801f09ee210c23b8b7a800b00140058011002601f407f80e70f9a237c05f90248027004c0088f110016001402080d901d203ac00a80c100f603e41c38fc10bc6000405e802901c5004e69880118016010400280d9002203b401c80011aea00dc1c3808503b24942008c00b000a000402080d900220374009801f023a03f4481824d017a13e407d40138022036402080dd0016001400080c7007a17cc75d80d901c202f2008c00b0082001406c802d005e0e1c00880c701a200f405f85f31946420c07092650f9a008407a8012802300b4020802f070e004400a8e0900be0014000801701b2011c07c84f1181a007c00b80db159e116c0e387d0808f00b4020802f070e002c002803791be1f3405f8ca2805f00b40058005002e03fc20d8427001a2f9c017800101b2240c05e84f701f500be213841b022d00b60028041230a009a010c0ff01f201dc05380ab001a0084063935e8043036400f84f1004203ea009c0ff01f200140008041002e03646d8810324ca17e42f98287007a18d40638109011613c40308acf022602b2005c041000a036400580f901fe028c0858db11a0e004c016802724ca17cc143803d007e042405f9246805b341c00580a301fe0104704839b072a032c0348108804f000406c806700c9004e683800b014603fc07c80d90216010406e800500021e147888db701ce04bc43a801502061e5c1c38c031049002e00580c709ea01b41d683a70736011c06c8d07011208cc28f92450a2e02848188027002636dc0324013801a0014000801703f6290c61e89a1085e004c38c402781da335a009c2e113ad002e03680bf000a0004020801700d6085c005924d0175002e03683a7075a013c03683ad074e0e6c023800b200a003406c802720ba004a013c0d9003e02c427b805c804313fc27b8b4c801700bc2e3802100d6085c03683ad074e011c020801701b23c4401385ef018a00b411a8ead077a2ac42e4811d0126002a016c5c7044600b2013c5c7007a4ba41fd803700de169c013406f8182339a010c0470be200f431a8637004101ae03683a7008e001423584730be217d42fc844f19b201aa036c047000a2a62023c0331c42010402380cb00d20e3c068801f007e17cc00b80d9214e27146df86e501ae447c586806f16ae0172034c03f0bde032c31a8041076247448e181950b5d011e01980bf037a065402386350c6e4daa023c033008e0122033c1c701c501965fe8bf908f62c02027c5c70801011e1d3803d0be211ac05f9025075a0e6c06c807500f2026405080e7012a147c278806c800b011c8e7804f00ca030c07b803d000a4ba2032c1cd23762b52027c0f901fe36b2023d1cf02ea030c07b803d0c6a18dc2e88052802f005c06c80410d8a00040e38900802f010406c890100c6011c03f804f17be073400b838723964942027c047039a099406c8ad5021d011e0e780628053000402780290ace3f2200ec0670082007c06c806900e6021c7aa831114a6307404f86d71dd243f404180a501522a2c50a808f003a011c341925b00ca2ffa043c0d9003e0104033806900e6003404b8407010e026c04f811d183e108c278847b02be2c2a04fcc2f183a166c2d085a502b9026e06c80410136000402b8c2f183a16948fe8bd317fe06443658b251e22240a04dc0d90136015c1328c2e813701040e7408781b2007c020806700d201cc043809b0002073c02b826317fd026e2b387f4810f010406c808700aa0b6c4804087801a021c04785670002010408881ce811f007c06c8b4d168e108c278815f08f62b9a043c04101b2007c27f88f3007623b423a83010aca1d6a039cbdb17c2108c278815f249d01a60338477003d019e02080d917b201a40068f550622294c60a90e9183243f41238067181e3ba436b8a85010602940548a0f168a00740a08cff008d019e02080d91eaa305400f806709f204145a24067915a0ef418880d921d230641238067019600fc31a928a80cf103c52983ad073e283c60283df150a027c0338141028e2d1458f811f015d019e082806680d3007c06c806909fe13dc0398b4480d32f6404b80d911e600ec1388069168a021c20484d718f9021e06c8073982a034c378406997b200ec138809701b20594039806900363052034c409044a361a00fc01f0083013406740359aea) (q (ReplayFast.packedGroup 3 0x32000c0050012001c008800b007600043f24011899e0032007c05900aa03c4031400d8012001c005c00b0fee018c73786c5204601440708b78801703c403187f48003071c16d800b0001002600380051a0e0024079800d020200ac025400d80060ebc006800f039a00cc54c400d800601241d7839900ee01e401181cf0bc602dc3fa400980060eac68383a5000e00140188d5d02320ebc1cc8049238e312c849802300ee01e488f80b9001207346b78e9f0165001e0018119000d002e73786c520462de2003c043000b0334001c0050006034405f81b9000e0eb41c9800b008209fc01a87cd16f6472c23d8af08007) (ReplayFast.packedGroup 2 0x2740028003000e0004061800b023201340488045001218dc006800f11be29bc08082271131003e31b8635239e014c12b8d3d0229003602581b9108603945b7400b8002013406a805b049e1fea004cd0700e203ca000c0070002002402a800f00c6071c320805101c20a5a004c0010436)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30420 : (runProg 6 (evenMask 217) (s30420,get4 s30420 0) p30420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h56 h64 h76 h84 h90 h91 h100 h107 h110 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u67 := (R (R (R (R Z4038 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u69 := (R (R (R (R Z4040 u12 12) u56 56) u76 76) u120 120)
  have u20 := (R (R (R (R (R Z4765 u12 12) u56 56) u76 76) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z4796 u12 12) u56 56) u76 76) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z4810 u12 12) u56 56) u76 76) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30420 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4985,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1058 117),Z6816,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1976 u110 110),(R Z7739 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5626,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1232 u120 120),(R Z6992 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2242,Z3341⟩,⟨⟨Z635,(R (R Z5867 u56 56) u120 120),Z635,Z635⟩,⟨Z1614,(R Z7248 u28 28),Z1614,Z1614⟩,(R Z2475 u64 64),Z3633⟩,⟨⟨(R Z805 u76 76),(R Z6558 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1792 100),(R Z7528 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2663,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5040,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,Z6860,Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z7759 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3121⟩,⟨⟨(R u71 Z365 71),(R (R Z5714 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z7072 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2320,Z3388⟩,⟨⟨Z683,Z6030,Z683,Z683⟩,⟨Z1650,(R Z7357 u28 28),Z1650,Z1650⟩,Z2507,Z3694⟩,⟨⟨(R u65 Z854 65),Z6725,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1857 100),Z7581,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u117 Z2757 117),(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5289 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z6889,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z7830,Z2071,Z2071⟩,Z3211⟩,⟨⟨(R u65 Z427 65),Z5769,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1497 u125 125),(R Z7128 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u62 Z2364 62),Z3473⟩,⟨⟨(R u7 Z714 7),Z6386,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z7434 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2584 u58 58),Z3759⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6750,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1893 u5 5),Z7620,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4837 u12 12) u76 76)⟩⟩,⟨⟨⟨Z293,Z5549,Z293,Z293⟩,⟨(R u71 Z1171 71),Z6932,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2162 u58 58),(R Z3261 u125 125)⟩,⟨⟨Z493,(R (R Z5836 u56 56) u120 120),Z493,Z493⟩,⟨(R u27 Z1572 27),Z7185,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2435,Z3570⟩,⟨⟨(R u71 Z751 71),Z6466,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R Z7491 u28 28),Z1743,Z1743⟩,Z2620,Z3830⟩,⟨⟨(R u20 Z983 20),Z6791,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1935,(R Z7694 u28 28),Z1935,Z1935⟩,Z2869,(R (R Z4882 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5006,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u69 69),Z6835,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1986 7),(R Z7743 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨(R u7 Z337 7),Z5637,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z6996 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2254,Z3355⟩,⟨⟨(R Z646 u69 69),Z5974,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1634,(R Z7255 u28 28),Z1634,Z1634⟩,Z2487,Z3644⟩,⟨⟨(R Z809 u76 76),Z6646,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1845 100),Z7543,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2668,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5224,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,Z6870,Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z7764 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z369 71),Z5730,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1447,Z7086,Z1447,Z1447⟩,Z2336,Z3415⟩,⟨⟨Z690,Z6094,Z690,Z690⟩,⟨Z1654,Z7398,Z1654,Z1654⟩,(R u121 Z2535 121),Z3713⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z6731,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u100 Z1861 100),(R Z7589 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R (R u117 Z2766 117) u125 125),(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z5300 u56 56) u120 120),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z6893,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z7846,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z436,Z5777,Z436,Z436⟩,⟨(R u126 Z1536 126),(R Z7133 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2401,Z3517⟩,⟨⟨(R u7 Z722 7),Z6402,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z7448 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2598,Z3775⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6755,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u117 Z1900 117),Z7627,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2825,(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5569 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1177,Z6943,Z1177,Z1177⟩,Z2177,(R u126 Z3294 126)⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z5841,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1583,Z7193,Z1583,Z1583⟩,(R Z2448 u107 107),Z3589⟩,⟨⟨(R Z779 u12 12),Z6502,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1750 100),Z7498,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z2637 u59 59),Z3854⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6799,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1940,Z7709,Z1940,Z1940⟩,(R u121 Z2951 121),(R (R Z4887 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5015,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z6843 u28 28),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z7749 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R Z5644 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z7038,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,(R u100 Z2282 100),Z3375⟩,⟨⟨Z652,Z5994,Z652,Z652⟩,⟨Z1639,Z7262,Z1639,Z1639⟩,Z2498,Z3661⟩,⟨⟨(R u1 Z823 1),Z6710,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1849 100),Z7559,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2694,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5244 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,Z6878,Z1121,Z1121⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z7768 u28 28),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z5740 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u25 25) u30 30),Z7096,(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,(R (R Z2345 u110 110) u125 125),Z3443⟩,⟨⟨(R Z701 u110 110),Z6190,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1658,Z7408,Z1658,Z1658⟩,(R u121 (R u117 Z2544 117) 121),Z3729⟩,⟨⟨(R u26 Z882 26),Z6735,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u100 Z1865 100),(R Z7593 u28 28),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5311 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u7 Z1148 7),Z6897,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2119 121),Z3247⟩,⟨⟨Z473,Z5817,Z473,Z473⟩,⟨(R Z1547 u90 90),Z7158,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2409,Z3524⟩,⟨⟨(R u71 Z736 71),Z6418,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,Z7475,Z1729,Z1729⟩,Z2607,Z3784⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6769 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u117 Z1911 117),(R Z7648 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2850 u56 56),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5576,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1187 20),(R Z6961 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R Z2187 u110 110),(R Z3315 u120 120)⟩,⟨⟨(R Z621 u5 5),(R (R Z5850 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1595,(R Z7205 u28 28),Z1595,Z1595⟩,(R Z2452 u107 107),Z3611⟩,⟨⟨(R Z784 u12 12),Z6522,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u100 Z1754 100),Z7515,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2646,Z3861⟩,⟨⟨(R Z1044 u5 5),Z6804,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1957,Z7723,Z1957,Z1957⟩,(R u121 Z2956 121),(R (R Z4892 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5030,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1103,(R Z6847 u28 28),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R Z7753 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3117⟩,⟨⟨(R u71 Z361 71),Z5652,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z7055,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,Z2304,Z3382⟩,⟨⟨Z663,Z6014,Z663,Z663⟩,⟨Z1643,(R Z7297 u28 28),Z1643,Z1643⟩,(R Z2502 u110 110),Z3689⟩,⟨⟨(R u65 Z847 65),Z6717,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1853 100),Z7565,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5267,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,Z6885,Z1126,Z1126⟩,⟨Z2058,Z7808,Z2058,Z2058⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z418 65),Z5762,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,(R Z7108 u28 28),Z1487,Z1487⟩,(R u62 Z2356 62),Z3469⟩,⟨⟨Z705,Z6358,Z705,Z705⟩,⟨(R u1 Z1672 1),Z7416,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2560,Z3739⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6741,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1869 100),Z7603,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u62 Z2792 62),(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,Z5519,Z289,Z289⟩,⟨(R u71 Z1163 71),Z6902,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2136,Z3257⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5825 u56 56) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1557,Z7177,Z1557,Z1557⟩,Z2425,Z3563⟩,⟨⟨(R u71 Z745 71),Z6442,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1738 u36 36),Z7484,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2612,Z3821⟩,⟨⟨(R u20 Z976 20),Z6779,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1925,(R Z7690 u28 28),Z1925,Z1925⟩,(R u117 Z2864 117),(R (R Z4876 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5586,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R Z6982 u28 28),Z1222,Z1222⟩,(R u43 Z2196 43),Z3321⟩,⟨⟨Z628,Z5856,Z628,Z628⟩,⟨Z1603,(R Z7217 u28 28),Z1603,Z1603⟩,Z2461,Z3616⟩,⟨⟨Z798,(R Z6542 u28 28),Z798,Z798⟩,⟨Z1758,(R Z7522 u28 28),Z1758,Z1758⟩,Z2658,Z3866⟩,⟨⟨Z1051,Z6811,Z1051,Z1051⟩,⟨Z1969,(R Z7734 u28 28),Z1969,Z1969⟩,(R u121 Z2963 121),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5002,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1062 117),(R Z6829 u28 28),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z7740 u28 28),Z1977,Z1977⟩,(R u121 Z3045 121)⟩,⟨⟨Z334,Z5633,Z334,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6993 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u43 Z2243 43),Z3351⟩,⟨⟨Z637,(R (R Z5872 u56 56) u120 120),Z637,Z637⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7252 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2477 u64 64),Z3635⟩,⟨⟨(R Z806 u76 76),(R Z6562 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1794 100),(R Z7529 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2664,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5044 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1110,Z6865,Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z7760 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3123⟩,⟨⟨(R u71 Z366 71),Z5715,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z7082,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,Z2321,Z3390⟩,⟨⟨Z684,Z6050,Z684,Z684⟩,⟨Z1651,(R Z7358 u28 28),Z1651,Z1651⟩,(R u57 Z2509 57),Z3696⟩,⟨⟨(R u65 Z856 65),Z6726,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1858 100),Z7584,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u117 Z2758 117),(R (R Z4771 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z5292,Z87,Z87⟩,⟨(R u7 Z1135 7),Z6890,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),Z7831,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3231⟩,⟨⟨(R u65 Z428 65),(R (R Z5771 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1498 u125 125),(R Z7129 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u62 Z2365 62),Z3475⟩,⟨⟨(R u7 Z716 7),Z6390,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z7442,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2586 u58 58),Z3760⟩,⟨⟨Z917,Z6751,Z917,Z917⟩,⟨(R (R Z1894 u5 5) u53 53),Z7623,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,(R u126 Z2815 126),(R (R Z4851 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5560,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1172 71),Z6933,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2164,(R Z3263 u125 125)⟩,⟨⟨(R u43 Z506 43),Z5837,(R u43 Z506 43),(R u43 Z506 43)⟩,⟨Z1577,Z7186,Z1577,Z1577⟩,Z2437,Z3572⟩,⟨⟨Z754,Z6482,Z754,Z754⟩,⟨Z1744,Z7494,Z1744,Z1744⟩,Z2623,Z3833⟩,⟨⟨(R u20 Z986 20),Z6793,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1936,(R Z7695 u28 28),Z1936,Z1936⟩,(R Z2876 u120 120),(R (R Z4883 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5010,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1076,Z6837,Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z7745 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071⟩,⟨⟨(R u7 Z338 7),Z5638,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6998 u28 28),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R (R Z2268 u12 12) u36 36),Z3359⟩,⟨⟨(R Z647 u69 69),Z5978,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1635,(R Z7256 u28 28),Z1635,Z1635⟩,Z2488,Z3645⟩,⟨⟨(R Z810 u76 76),Z6650,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1846 100),Z7548,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u20 Z2670 20),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5229,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,Z6874,Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z7765 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z370 71),Z5732,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,Z7088,Z1461,Z1461⟩,Z2339,Z3417⟩,⟨⟨Z692,Z6118,Z692,Z692⟩,⟨Z1655,Z7400,Z1655,Z1655⟩,(R u121 (R u117 Z2538 117) 121),Z3715⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6732,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u100 Z1862 100),(R Z7590 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R u117 Z2767 117) u125 125),(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z247,Z5302,Z247,Z247⟩,⟨(R u7 Z1143 7),Z6894,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7849,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3242⟩,⟨⟨Z440,(R (R Z5780 u56 56) u120 120),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z7134 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u43 Z2402 43),Z3519⟩,⟨⟨(R u7 Z723 7),Z6406,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R Z7449 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2599,Z3776⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6760,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u117 Z1903 117),Z7630,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z2846 u53 53) u56 56),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5570,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z6946,Z1182,Z1182⟩,(R Z2183 u110 110),(R u126 Z3302 126)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z5842,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1588,Z7202,Z1588,Z1588⟩,(R Z2449 u107 107),Z3591⟩,⟨⟨(R Z780 u12 12),Z6506,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1751 100),Z7499,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2643,Z3858⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6801,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1951,Z7715,Z1951,Z1951⟩,(R u121 Z2952 121),(R (R Z4888 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5018 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,(R Z6844 u28 28),Z1083,Z1083⟩,⟨(R u7 Z1995 7),(R Z7750 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),Z5646,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7039,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u100 Z2285 100),Z3376⟩,⟨⟨Z653,Z5998,Z653,Z653⟩,⟨Z1640,Z7285,Z1640,Z1640⟩,Z2499,Z3663⟩,⟨⟨(R u65 Z840 65),Z6713,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1850 100),Z7561,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u100 Z2695 100),Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5258,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1123,Z6879,Z1123,Z1123⟩,⟨(R (R Z2055 u36 36) u56 56),Z7778,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5744 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1475,(R Z7097 u28 28),Z1475,Z1475⟩,(R (R Z2346 u110 110) u125 125),Z3445⟩,⟨⟨(R Z702 u110 110),Z6306,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1659,Z7409,Z1659,Z1659⟩,(R u121 Z2548 121),Z3733⟩,⟨⟨Z897,Z6737,Z897,Z897⟩,⟨(R u100 Z1866 100),(R Z7594 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2772,(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5514,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u7 Z1149 7),Z6898,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2126 121),Z3254⟩,⟨⟨Z484,Z5818,Z484,Z484⟩,⟨Z1553,Z7168,Z1553,Z1553⟩,Z2411,Z3525⟩,⟨⟨(R u71 Z739 71),Z6422,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1734 u36 36),Z7476,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2608,Z3810⟩,⟨⟨(R u20 Z971 20),Z6770,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u117 Z1914 117),(R Z7649 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2851 u53 53),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5578 u56 56) u120 120),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u20 Z1193 20),Z6966,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2188 u110 110),Z3317⟩,⟨⟨(R Z623 u5 5),(R (R Z5851 u56 56) u120 120),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R Z1600 u91 91),Z7211,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R Z2453 u107 107),Z3613⟩,⟨⟨Z787,Z6526,Z787,Z787⟩,⟨Z1755,Z7518,Z1755,Z1755⟩,Z2649,Z3862⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z6807,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,⟨Z1960,Z7724,Z1960,Z1960⟩,(R u121 Z2957 121),(R (R Z4893 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5033 u56 56) u120 120),Z35,Z35⟩,⟨Z1105,Z6854,Z1105,Z1105⟩,⟨(R u71 Z2010 71),(R Z7754 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3118⟩,⟨⟨(R u71 Z362 71),Z5709,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R Z7058 u28 28),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59)⟩,Z2310,Z3384⟩,⟨⟨Z667,Z6018,Z667,Z667⟩,⟨Z1644,Z7298,Z1644,Z1644⟩,(R Z2503 u110 110),Z3690⟩,⟨⟨(R u65 Z849 65),Z6718,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1854 100),(R Z7568 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u117 Z2748 117),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5271,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z6886,Z1127,Z1127⟩,⟨(R u100 Z2061 100),Z7813,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z5765 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1490,(R Z7118 u28 28),Z1490,Z1490⟩,(R u62 Z2358 62),Z3470⟩,⟨⟨(R u7 Z707 7),(R Z6362 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z7418,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2572,Z3750⟩,⟨⟨(R Z913 u84 84),Z6744,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1870 100),Z7609,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R (R Z2795 u53 53) u56 56),(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R (R Z5539 u56 56) u120 120),Z290,Z290⟩,⟨(R u71 Z1165 71),Z6918,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2151,(R Z3258 u125 125)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5827,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u27 Z1560 27),(R Z7178 u28 28),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2429,Z3564⟩,⟨⟨(R u71 Z746 71),Z6446,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1739 100),Z7486,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2613,Z3823⟩,⟨⟨(R u20 Z977 20),Z6780,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1928,(R Z7691 u28 28),Z1928,Z1928⟩,(R u117 Z2865 117),(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5605 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),Z6987,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u43 Z2198 43),Z3326⟩,⟨⟨Z629,(R (R Z5860 u56 56) u120 120),Z629,Z629⟩,⟨(R Z1604 u91 91),(R Z7238 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2463,Z3619⟩,⟨⟨Z799,(R Z6550 u28 28),Z799,Z799⟩,⟨Z1763,(R Z7524 u28 28),Z1763,Z1763⟩,Z2660,Z3868⟩,⟨⟨(R u117 Z1053 117),Z6813,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1971 u110 110),(R Z7736 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R u121 Z2964 121) u125 125),(R (R (R (R Z4902 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5004,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),Z6830,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1981 7),(R Z7741 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z5635 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6994 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u43 Z2245 43),Z3352⟩,⟨⟨Z641,Z5954,Z641,Z641⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7253 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2485,Z3641⟩,⟨⟨(R Z807 u76 76),(R Z6566 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1797 100),(R Z7530 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2665,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5048 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,Z6867,Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R Z7761 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z367 71),Z5725,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z7084,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,Z2332,Z3412⟩,⟨⟨Z686,Z6058,Z686,Z686⟩,⟨Z1652,(R Z7359 u28 28),Z1652,Z1652⟩,(R u57 Z2516 57),Z3707⟩,⟨⟨Z859,Z6728,Z859,Z859⟩,⟨(R u100 Z1859 100),Z7586,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u117 Z2761 117),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5295 u56 56) u120 120),Z141,Z141⟩,⟨(R u7 Z1137 7),(R Z6891 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u120 120),Z7837,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z430 65),Z5772,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R Z7130 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u62 Z2367 62),Z3509⟩,⟨⟨(R u7 Z719 7),Z6394,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z7446 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2589,Z3762⟩,⟨⟨(R u27 (R u20 Z919 20) 27),Z6753,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R (R Z1897 u5 5) u53 53),Z7624,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R u126 Z2816 126),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5563 u56 56) u120 120),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1174 71),(R Z6936 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2166,(R u126 Z3291 126)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5838,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1581,Z7189,Z1581,Z1581⟩,Z2441,Z3575⟩,⟨⟨Z758,Z6490,Z758,Z758⟩,⟨Z1746,Z7496,Z1746,Z1746⟩,Z2625,Z3837⟩,⟨⟨(R u20 Z989 20),Z6795,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1937,(R Z7696 u28 28),Z1937,Z1937⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59),(R (R Z4884 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5013,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z6839 u28 28),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z7747 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z5640 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z6999 u28 28),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u100 Z2279 100),Z3372⟩,⟨⟨(R Z649 u69 69),Z5986,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1637,Z7258,Z1637,Z1637⟩,Z2489,Z3649⟩,⟨⟨Z811,Z6682,Z811,Z811⟩,⟨(R u100 Z1847 100),Z7549,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u20 Z2675 20),Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5232 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,Z6875,Z1118,Z1118⟩,⟨Z2030,(R Z7766 u28 28),Z2030,Z2030⟩,(R u62 Z3182 62)⟩,⟨⟨Z386,(R (R Z5735 u56 56) u120 120),Z386,Z386⟩,⟨(R (R Z1469 u25 25) u30 30),Z7091,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,(R (R Z2342 u110 110) u125 125),Z3420⟩,⟨⟨Z695,(R Z6130 u28 28),Z695,Z695⟩,⟨Z1656,Z7403,Z1656,Z1656⟩,(R u121 Z2541 121),Z3726⟩,⟨⟨(R u20 Z877 20),Z6733,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1863 100),(R Z7591 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R u117 Z2769 117) u125 125),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5304 u56 56) u120 120),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u7 Z1145 7),Z6895,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z7852,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3245⟩,⟨⟨(R u26 Z459 26),(R (R Z5786 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1542 126),(R Z7135 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2404,Z3521⟩,⟨⟨(R u7 Z725 7),(R Z6410 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,(R Z7450 u28 28),Z1706,Z1706⟩,Z2602,Z3780⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6762,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u117 Z1905 117),Z7631,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5571,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1183 20),Z6957,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R Z2185 u110 110),(R u126 Z3303 126)⟩,⟨⟨Z599,(R (R Z5844 u56 56) u120 120),Z599,Z599⟩,⟨Z1589,Z7203,Z1589,Z1589⟩,(R Z2450 u107 107),Z3593⟩,⟨⟨Z782,Z6514,Z782,Z782⟩,⟨(R u100 Z1752 100),Z7503,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2644,Z3859⟩,⟨⟨Z1023,Z6802,Z1023,Z1023⟩,⟨Z1953,Z7719,Z1953,Z1953⟩,(R u121 Z2953 121),(R (R Z4889 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5019,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z6845 u28 28),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z7751 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3102⟩,⟨⟨(R u7 Z343 7),(R (R Z5650 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u27 Z1358 27),(R Z7043 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R (R Z2291 u76 76) u107 107),Z3378⟩,⟨⟨Z654,Z6002,Z654,Z654⟩,⟨Z1641,Z7293,Z1641,Z1641⟩,Z2500,Z3665⟩,⟨⟨(R u65 Z843 65),Z6715,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1851 100),Z7562,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u100 Z2700 100),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5261,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,Z6881,Z1124,Z1124⟩,⟨(R (R Z2056 u36 36) u56 56),Z7779,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5751 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,Z7098,Z1484,Z1484⟩,(R u62 Z2351 62),Z3446⟩,⟨⟨(R Z703 u110 110),Z6350,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1663 1),Z7412,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2550 117) 121),Z3735⟩,⟨⟨Z909,(R Z6738 u28 28),Z909,Z909⟩,⟨(R u100 Z1867 100),(R Z7595 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u62 Z2789 62),(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z5515,Z287,Z287⟩,⟨(R u71 Z1158 71),Z6899,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2128 121),Z3255⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5820 u56 56) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u27 Z1554 27),Z7173,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u43 Z2413 43),Z3531⟩,⟨⟨(R u71 Z740 71),Z6426,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1735 u36 36),Z7481,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2610,Z3818⟩,⟨⟨(R u20 Z973 20),Z6772,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1919 u69 69),(R Z7650 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u117 Z2862 117),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5580,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),Z6968,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u43 Z2191 43),Z3318⟩,⟨⟨(R Z625 u5 5),Z5852,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1601 u91 91),Z7212,(R Z1601 u91 91),(R Z1601 u91 91)⟩,Z2454,Z3614⟩,⟨⟨Z788,Z6530,Z788,Z788⟩,⟨Z1756,Z7519,Z1756,Z1756⟩,Z2651,Z3863⟩,⟨⟨(R (R Z1047 u5 5) u53 53),(R Z6808 u28 28),(R (R Z1047 u5 5) u53 53),(R (R Z1047 u5 5) u53 53)⟩,⟨Z1963,Z7727,Z1963,Z1963⟩,(R u121 Z2961 121),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5036,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,Z6857,Z1106,Z1106⟩,⟨(R u71 Z2012 71),(R Z7756 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3119⟩,⟨⟨(R u71 Z363 71),Z5710,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z7068,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,Z2316,Z3385⟩,⟨⟨Z679,Z6022,Z679,Z679⟩,⟨Z1646,(R Z7322 u28 28),Z1646,Z1646⟩,(R Z2504 u110 110),Z3691⟩,⟨⟨(R u65 Z851 65),Z6720,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1855 100),(R Z7578 u28 28),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u117 Z2749 117),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5272,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z6887,Z1128,Z1128⟩,⟨(R u100 Z2067 100),Z7822,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z422 65),Z5766,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1495 u125 125),Z7124,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u62 Z2360 62),Z3471⟩,⟨⟨(R u7 Z710 7),Z6370,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z7419,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2576,Z3753⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6746,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,Z7615,Z1871,Z1871⟩,(R u126 (R u117 Z2803 117) 126),(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨Z291,Z5545,Z291,Z291⟩,⟨(R u71 Z1167 71),Z6919,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2157 u58 58),(R Z3259 u125 125)⟩,⟨⟨(R Z491 u90 90),(R (R Z5829 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u27 Z1564 27),Z7179,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2430,Z3566⟩,⟨⟨(R u71 Z748 71),Z6450,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1740 100),Z7489,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2614,Z3824⟩,⟨⟨(R u20 Z980 20),Z6782,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1930,(R Z7692 u28 28),Z1930,Z1930⟩,(R u117 Z2866 117),(R (R Z4878 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5614 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6989,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u43 Z2204 43),Z3328⟩,⟨⟨Z631,(R (R Z5861 u56 56) u120 120),Z631,Z631⟩,⟨(R Z1605 u91 91),Z7241,(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2469,Z3620⟩,⟨⟨Z800,(R Z6554 u28 28),Z800,Z800⟩,⟨Z1765,(R Z7526 u28 28),Z1765,Z1765⟩,Z2661,Z3873⟩,⟨⟨Z1054,Z6814,Z1054,Z1054⟩,⟨(R Z1974 u110 110),(R Z7737 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4934 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5005,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),Z6832,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1984 7),(R Z7742 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z336 7),Z5636,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R Z6995 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u43 Z2248 43),Z3353⟩,⟨⟨Z644,Z5970,Z644,Z644⟩,⟨Z1633,(R Z7254 u28 28),Z1633,Z1633⟩,Z2486,Z3642⟩,⟨⟨Z808,Z6622,Z808,Z808⟩,⟨(R (R Z1817 u67 67) u107 107),Z7535,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2666,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5054 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z6869,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z7763 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z368 71),Z5726,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7085 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2334,Z3413⟩,⟨⟨Z689,(R Z6062 u28 28),Z689,Z689⟩,⟨Z1653,Z7367,Z1653,Z1653⟩,(R u57 Z2522 57),Z3708⟩,⟨⟨Z864,Z6729,Z864,Z864⟩,⟨(R u100 Z1860 100),(R Z7588 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u117 Z2764 117),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z5298,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R u7 Z1139 7),Z6892,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7844,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5776 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R Z7132 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u62 Z2368 62),Z3512⟩,⟨⟨(R u7 Z720 7),Z6398,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z7447 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2596,Z3763⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z6754 u28 28),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1899,Z7625,Z1899,Z1899⟩,(R u126 Z2818 126),(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5565,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1175 71),Z6939,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2171,(R u126 Z3293 126)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5840 u56 56) u120 120),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1582,(R Z7192 u28 28),Z1582,Z1582⟩,Z2443,Z3579⟩,⟨⟨Z774,(R Z6494 u28 28),Z774,Z774⟩,⟨(R u100 Z1749 100),Z7497,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2632,Z3840⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z6796 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1939,Z7703,Z1939,Z1939⟩,(R u121 Z2949 121),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5014,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z6841 u28 28),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z7748 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z340 7),Z5642,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z7037,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2280,Z3373⟩,⟨⟨(R Z651 u69 69),(R Z5990 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1638,Z7261,Z1638,Z1638⟩,Z2490,Z3651⟩,⟨⟨(R u1 Z817 1),Z6694,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1848 100),Z7558,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u20 Z2681 20),Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5241,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,Z6876,Z1119,Z1119⟩,⟨(R Z2052 u36 36),(R Z7767 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u62 Z3191 62)⟩,⟨⟨Z387,Z5736,Z387,Z387⟩,⟨(R (R Z1470 u25 25) u30 30),Z7093,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,(R (R Z2344 u110 110) u125 125),Z3441⟩,⟨⟨(R Z700 u110 110),Z6178,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1657,Z7405,Z1657,Z1657⟩,(R u121 Z2542 121),Z3727⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6734,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u100 Z1864 100),(R Z7592 u28 28),(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4813 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5310 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1146 7),Z6896,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2117 121),Z3246⟩,⟨⟨(R Z462 u12 12),(R (R Z5787 u56 56) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1546 126),(R Z7136 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u43 Z2407 43),Z3522⟩,⟨⟨(R u71 Z733 71),(R Z6411 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z7451 u28 28),Z1712,Z1712⟩,Z2605,Z3783⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6764,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u117 Z1909 117),(R Z7647 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2849 u53 53) u56 56),(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5574 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1184,Z6960,Z1184,Z1184⟩,Z2186,(R u126 Z3306 126)⟩,⟨⟨(R Z620 u5 5),Z5846,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1594,Z7204,Z1594,Z1594⟩,Z2451,Z3606⟩,⟨⟨(R Z783 u12 12),Z6518,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1753 100),(R Z7512 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2645,Z3860⟩,⟨⟨Z1025,Z6803,Z1025,Z1025⟩,⟨Z1954,Z7720,Z1954,Z1954⟩,(R u121 Z2955 121),(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5029,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R Z6846 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),(R Z7752 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3106⟩,⟨⟨(R u7 Z344 7),(R (R Z5651 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z7054,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,Z2295,Z3380⟩,⟨⟨Z657,Z6010,Z657,Z657⟩,⟨Z1642,Z7294,Z1642,Z1642⟩,(R Z2501 u110 110),Z3670⟩,⟨⟨(R u65 Z845 65),Z6716,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1852 100),Z7564,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u100 Z2706 100),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5265 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,Z6884,Z1125,Z1125⟩,⟨(R u100 Z2057 100),Z7791,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z415 65),Z5761,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,Z7105,Z1485,Z1485⟩,(R u62 Z2354 62),Z3449⟩,⟨⟨(R Z704 u110 110),Z6354,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1666 1),(R Z7413 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 (R u117 Z2551 117) 121),Z3737⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6739,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1868 100),(R Z7596 u28 28),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u62 Z2790 62),(R (R Z4827 u12 12) u76 76)⟩⟩,⟨⟨⟨Z288,Z5516,Z288,Z288⟩,⟨(R u71 Z1161 71),Z6900,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2131 u107 107),Z3256⟩,⟨⟨(R Z488 u76 76),Z5821,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1555,Z7175,Z1555,Z1555⟩,(R u43 Z2420 43),Z3550⟩,⟨⟨(R u71 Z742 71),Z6430,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1736 u36 36),Z7482,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2611,Z3820⟩,⟨⟨(R u20 Z974 20),Z6775,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1924,(R Z7688 u28 28),Z1924,Z1924⟩,(R u117 Z2863 117),(R (R Z4867 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5585 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,Z6969,Z1210,Z1210⟩,(R u43 Z2194 43),Z3319⟩,⟨⟨Z626,(R (R Z5854 u56 56) u120 120),Z626,Z626⟩,⟨(R Z1602 u91 91),Z7216,(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2459,Z3615⟩,⟨⟨Z794,(R Z6538 u28 28),Z794,Z794⟩,⟨Z1757,Z7520,Z1757,Z1757⟩,Z2656,Z3864⟩,⟨⟨(R (R Z1049 u5 5) u53 53),Z6809,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,⟨Z1966,(R Z7733 u28 28),Z1966,Z1966⟩,(R u121 Z2962 121),(R (R Z4897 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5039 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,Z6858,Z1107,Z1107⟩,⟨(R u71 Z2013 71),(R Z7758 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3120⟩,⟨⟨(R u71 Z364 71),Z5711,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z7069,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2318,Z3386⟩,⟨⟨Z680,Z6026,Z680,Z680⟩,⟨Z1649,(R Z7355 u28 28),Z1649,Z1649⟩,(R Z2506 u110 110),Z3692⟩,⟨⟨(R u65 Z853 65),Z6723,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1856 100),Z7579,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u117 Z2755 117),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5274 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z6888,Z1129,Z1129⟩,⟨(R u100 Z2069 100),Z7825,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u65 Z424 65),Z5768,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1496 u125 125),Z7126,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u62 Z2362 62),Z3472⟩,⟨⟨(R u7 Z713 7),Z6374,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z7421,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2582 u58 58),Z3756⟩,⟨⟨(R Z915 u90 90),Z6748,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1873,Z7619,Z1873,Z1873⟩,(R u126 (R u117 Z2806 117) 126),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z292,(R (R Z5548 u56 56) u120 120),Z292,Z292⟩,⟨(R u71 Z1169 71),(R Z6922 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2159 u58 58),(R Z3260 u125 125)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5835 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u27 Z1566 27),Z7184,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2431,Z3568⟩,⟨⟨(R u71 Z749 71),Z6462,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1741 100),Z7490,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2619,Z3825⟩,⟨⟨(R u20 Z982 20),(R Z6783 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1931,(R Z7693 u28 28),Z1931,Z1931⟩,Z2868,(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5615,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6990,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u43 Z2207 43),Z3339⟩,⟨⟨Z632,(R (R Z5866 u56 56) u120 120),Z632,Z632⟩,⟨Z1606,Z7245,Z1606,Z1606⟩,Z2472,Z3632⟩,⟨⟨Z804,(R Z6555 u28 28),Z804,Z804⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z7527 u28 28),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2662,Z3874⟩,⟨⟨(R u117 Z1056 117),Z6815,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1975 u110 110),(R Z7738 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 (R u121 Z2996 121) 126),Z4973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30420 ok30420)
