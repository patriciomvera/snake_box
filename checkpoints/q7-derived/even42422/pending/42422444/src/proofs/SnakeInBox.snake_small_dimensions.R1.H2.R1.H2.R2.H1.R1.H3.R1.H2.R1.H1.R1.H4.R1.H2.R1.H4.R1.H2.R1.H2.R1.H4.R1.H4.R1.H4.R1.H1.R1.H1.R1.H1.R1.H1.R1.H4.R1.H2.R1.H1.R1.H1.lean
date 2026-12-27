import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s11214 : Store4 := (node (node (node (node (node (lf 1204357) (lf 954875284611940484) (lf 119859250413626) (lf 1204357)) (node (lf 7748434236364146507923) (lf 14295916739) (lf 8191327236412815376420) (lf 7748434236364146507923)) (node (lf 14966579351) (lf 61029808136231) (lf 14966579351) (lf 14966579351)) (node (lf 12550856883) (lf 3162391) (lf 12550856883) (lf 12550856883))) (node (node (lf 1351813) (lf 14564335817) (lf 828752500516749320) (lf 1351813)) (node (lf 18143619768329) (lf 729113) (lf 999917870841004074) (lf 18143619768329)) (node (lf 6778363941) (lf 15973834954) (lf 6778363941) (lf 6778363941)) (node (lf 105015642742935) (lf 116558433779736) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 918828891648401540) (lf 1053962173398212802) (lf 972854491231895564) (lf 918828891648401540)) (node (lf 120407194837147) (lf 122060489179290) (lf 127556101013566) (lf 120407194837147)) (node (lf 3288637449) (lf 1076488969238724782) (lf 3288637449) (lf 3288637449)) (node (lf 516151) (lf 102266124582956) (lf 516151) (lf 516151))) (node (node (lf 10805715085) (lf 14966972619) (lf 8191210135125922136086) (lf 10805715085)) (node (lf 87971467526284) (lf 7181492323) (lf 1044953874094030918) (lf 87971467526284)) (node (lf 3154468903) (lf 16577781943) (lf 3154468903) (lf 3154468903)) (node (lf 13624729795) (lf 116561923440716) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 1597587) (lf 6912811079) (lf 8634031099575349706824) (lf 1597587)) (node (lf 117108525703317) (lf 981901281160872082) (lf 127555698212902) (lf 117108525703317)) (node (lf 88521223381137) (lf 8781695141208057757862) (lf 88521223381137) (lf 88521223381137)) (node (lf 12550824083) (lf 3326251) (lf 12550824083) (lf 12550824083))) (node (node (lf 109961364447364) (lf 15638012041) (lf 972878683709308936) (lf 109961364447364)) (node (lf 119307817394327) (lf 14564360392) (lf 972878686393663536) (lf 119307817394327)) (node (lf 125355869642914) (lf 7315742765) (lf 125355869642914) (lf 125355869642914)) (node (lf 9076653869361651826838) (lf 109961632350236) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 1695889) (lf 114912724082829) (lf 8191327223218675843084) (lf 1695889)) (node (lf 120409073901723) (lf 6241869853) (lf 127556906319946) (lf 120409073901723)) (node (lf 1417261) (lf 1908945) (lf 1417261) (lf 1417261)) (node (lf 105015844192430) (lf 8634031084182186917932) (lf 105015844192430) (lf 105015844192430))) (node (node (lf 14026940553) (lf 16040845519) (lf 8191327234213792120864) (lf 14026940553)) (node (lf 4228112411) (lf 15369789603) (lf 8191327260602071187536) (lf 4228112411)) (node (lf 16040468655) (lf 7449862207) (lf 16040468655) (lf 16040468655)) (node (lf 13758963907) (lf 126458065109076) (lf 13758963907) (lf 13758963907)))) (node (node (node (lf 1409359877) (lf 1646665) (lf 126457528238156) (lf 1409359877)) (node (lf 954848893111279748) (lf 14564368533) (lf 8781623047872106397734) (lf 954848893111279748)) (node (lf 2886000675) (lf 15638257893) (lf 2886000675) (lf 2886000675)) (node (lf 105015777091763) (lf 3309935) (lf 105015777091763) (lf 105015777091763))) (node (node (lf 112709673787525) (lf 129206509478091) (lf 1044949471886704648) (lf 112709673787525)) (node (lf 119309428072601) (lf 423388948615282762) (lf 1044943977012838448) (lf 119309428072601)) (node (lf 127005875298467) (lf 1957999) (lf 127005875298467) (lf 127005875298467)) (node (lf 34088820293674) (lf 116558702215196) (lf 34088820293674) (lf 34088820293674))) (node (node (lf 113261375897744) (lf 1695823) (lf 828750302298767380) (lf 113261375897744)) (node (lf 981886983952621714) (lf 1826911) (lf 1071975470918910040) (lf 981886983952621714)) (node (lf 26941055082509) (lf 6577340466) (lf 26941055082509) (lf 26941055082509)) (node (lf 4228259873) (lf 125355869110316) (lf 4228259873) (lf 4228259873))) (node (node (lf 10403094675) (lf 14027432137) (lf 972867685371428900) (lf 10403094675)) (node (lf 6375858207) (lf 15772442787) (lf 1071984269159415896) (lf 6375858207)) (node (lf 1450033) (lf 3187075) (lf 1450033) (lf 1450033)) (node (lf 14295867593) (lf 1884262) (lf 14295867593) (lf 14295867593)))) (node (node (node (lf 11074117765) (lf 48933703852041) (lf 126458467762266) (lf 11074117765)) (node (lf 100066162565266) (lf 1777753) (lf 972874282441244714) (lf 100066162565266)) (node (lf 12013854883) (lf 61030076604459) (lf 12013854883) (lf 12013854883)) (node (lf 135802505339063) (lf 3219847) (lf 135802505339063) (lf 135802505339063))) (node (node (lf 112711552835717) (lf 129207314800843) (lf 1071984263790706696) (lf 112711552835717)) (node (lf 7969822190145161560200) (lf 122610245001371) (lf 8781623053369664536624) (lf 7969822190145161560200)) (node (lf 126456052433063) (lf 16040943847) (lf 126456052433063) (lf 126456052433063)) (node (lf 12550815898) (lf 125355869110316) (lf 12550815898) (lf 12550815898))) (node (node (lf 2214731785) (lf 14027448519) (lf 8191048005539336503318) (lf 2214731785)) (node (lf 86322065875085) (lf 14966964382) (lf 8191327250706466537534) (lf 86322065875085)) (node (lf 11812577420) (lf 1859795) (lf 11812577420) (lf 11812577420)) (node (lf 1630403) (lf 1523770) (lf 1630403) (lf 1630403))) (node (node (lf 12013723795) (lf 696403) (lf 972878685588357156) (lf 12013723795)) (node (lf 10671579287) (lf 15638241507) (lf 10671579287) (lf 10671579287)) (node (lf 11879686289) (lf 3293453) (lf 11879686289) (lf 11879686289)) (node (lf 15369674957) (lf 8633913996089433210934) (lf 15369674957) (lf 15369674957))))) (node (node (node (node (lf 1335429) (lf 1026932878649868420) (lf 126456320278586) (lf 1335429)) (node (lf 1220629) (lf 14295916691) (lf 8781623046772594769956) (lf 1220629)) (node (lf 14966841503) (lf 56631426072614) (lf 14966841503) (lf 14966841503)) (node (lf 12282388643) (lf 3195179) (lf 12282388643) (lf 12282388643))) (node (node (lf 9740205143287027277828) (lf 14027399305) (lf 828753600028393480) (lf 9740205143287027277828)) (node (lf 18143619751945) (lf 5973385289) (lf 127557845057578) (lf 18143619751945)) (node (lf 125905692565667) (lf 15772434634) (lf 125905692565667) (lf 125905692565667)) (node (lf 135802505322663) (lf 8634031073187070640152) (lf 135802505322663) (lf 135802505322663))) (node (node (lf 1216014783430770704) (lf 1679437) (lf 7969786150348663422988) (lf 1216014783430770704)) (node (lf 102814874558611) (lf 120410617757850) (lf 972886383511928902) (lf 102814874558611)) (node (lf 10994520702001000833058) (lf 1958121) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 516143) (lf 112161729380396) (lf 516143) (lf 516143))) (node (node (lf 11879456909) (lf 16040714443) (lf 972878684917268506) (lf 11879456909)) (node (lf 2214846487) (lf 15504023779) (lf 8781650087062056714310) (lf 2214846487)) (node (lf 4228243495) (lf 16577773750) (lf 4228243495) (lf 4228243495)) (node (lf 14161600707) (lf 1671244) (lf 14161600707) (lf 14161600707)))) (node (node (node (lf 1597603) (lf 113263121064130) (lf 116561923440716) (lf 1597603)) (node (lf 954848893111279762) (lf 50583441154130) (lf 1044939578295173158) (lf 954848893111279762)) (node (lf 88521290514576) (lf 9076843046387410583718) (lf 88521290514576) (lf 88521290514576)) (node (lf 1499191) (lf 3350935) (lf 1499191) (lf 1499191))) (node (node (lf 1155085) (lf 1663051) (lf 127555697967112) (lf 1155085)) (node (lf 101715631349909) (lf 14564262040) (lf 127555698294832) (lf 101715631349909)) (node (lf 125355399856260) (lf 7315693645) (lf 125355399856260) (lf 125355399856260)) (node (lf 9076653868811560468630) (lf 1277980) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1433759) (lf 13758980237) (lf 1044953870201716748) (lf 1433759)) (node (lf 120409073868947) (lf 6241820749) (lf 127557308973136) (lf 120409073868947)) (node (lf 26941055131685) (lf 1908913) (lf 26941055131685) (lf 26941055131685)) (node (lf 105015844192414) (lf 119858310889516) (lf 105015844192414) (lf 105015844192414))) (node (node (lf 11879587985) (lf 8781650092566125297862) (lf 8781623044573571514400) (lf 11879587985)) (node (lf 6375596059) (lf 15772475619) (lf 1044953874765119568) (lf 6375596059)) (node (lf 12819226791) (lf 901214) (lf 12819226791) (lf 12819226791)) (node (lf 14295867587) (lf 1785946) (lf 14295867587) (lf 14295867587)))) (node (node (node (lf 9463472261) (lf 48933703852103) (lf 128656551526476) (lf 9463472261)) (node (lf 10256632915856673923090) (lf 118761551708308) (lf 1044957170481479718) (lf 10256632915856673923090)) (node (lf 11208532131) (lf 15638241481) (lf 11208532131) (lf 11208532131)) (node (lf 101717107957927) (lf 3342703) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 95118293082253) (lf 120410282221763) (lf 1044953869933281288) (lf 95118293082253)) (node (lf 7969714099905612644488) (lf 414381199000682522) (lf 1044949474571059248) (lf 7969714099905612644488)) (node (lf 100067236438178) (lf 7449960551) (lf 100067236438178) (lf 100067236438178)) (node (lf 12752216242) (lf 8634103132980131954716) (lf 12752216242) (lf 12752216242))) (node (node (lf 1187857) (lf 5436465227) (lf 1044931880505704468) (lf 1187857)) (node (lf 1286173) (lf 778331) (lf 127558248497246) (lf 1286173)) (node (lf 486415151055323148) (lf 2023651) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 507952) (lf 128654404042796) (lf 507952) (lf 507952))) (node (node (lf 12013707411) (lf 14027432081) (lf 828759099465662500) (lf 12013707411)) (node (lf 10805829787) (lf 1876069) (lf 10805829787) (lf 10805829787)) (node (lf 401453) (lf 3178761) (lf 401453) (lf 401453)) (node (lf 15369609417) (lf 1917034) (lf 15369609417) (lf 15369609417)))) (node (node (node (lf 1155205) (lf 14564270279) (lf 828743704423596040) (lf 1155205)) (node (lf 1253401) (lf 5973385289) (lf 118759604551722) (lf 1253401)) (node (lf 15235080355) (lf 495455339820105802) (lf 15235080355) (lf 15235080355)) (node (lf 135802102669479) (lf 109961363914776) (lf 135802102669479) (lf 135802102669479))) (node (node (lf 112711552966797) (lf 981897982156300482) (lf 828752500785184780) (lf 112711552966797)) (node (lf 1269787) (lf 120410684874907) (lf 1044957171152568368) (lf 1269787)) (node (lf 3288653861) (lf 16040943791) (lf 3288653861) (lf 3288653861)) (node (lf 1564735) (lf 126455380754476) (lf 1564735) (lf 1564735))) (node (node (lf 3288473609) (lf 14966989007) (lf 828750302432985110) (lf 3288473609)) (node (lf 87971467575444) (lf 1859683) (lf 1044953873557159998) (lf 87971467575444)) (node (lf 11611177100) (lf 1859763) (lf 11611177100) (lf 11611177100)) (node (lf 1663171) (lf 112163608428616) (lf 1663171) (lf 1663171))) (node (node (lf 14161207443) (lf 6107603027) (lf 999900283352629284) (lf 14161207443)) (node (lf 12819095707) (lf 15369789605) (lf 12819095707) (lf 12819095707)) (node (lf 97318457409680) (lf 3162383) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295867525) (lf 8043681238323460374586) (lf 14295867525) (lf 14295867525))))) (node (node (node (node (lf 1597573) (lf 1026937276696379524) (lf 128655343566906) (lf 1597573)) (node (lf 86321931657363) (lf 14698569923) (lf 828759099599880230) (lf 86321931657363)) (node (lf 1318945) (lf 9076870068535266394310) (lf 1318945) (lf 1318945)) (node (lf 12282388627) (lf 3244331) (lf 12282388627) (lf 12282388627))) (node (node (lf 900803498022609028) (lf 15638143177) (lf 828759097586614280) (lf 900803498022609028)) (node (lf 101715094462613) (lf 5973385241) (lf 1071975465952673834) (lf 101715094462613)) (node (lf 125905692565637) (lf 7315742821) (lf 125905692565637) (lf 125905692565637)) (node (lf 135802505322647) (lf 8412490002516081475612) (lf 135802505322647) (lf 135802505322647))) (node (node (lf 1302673) (lf 486439342458880012) (lf 855785093665898508) (lf 1302673)) (node (lf 120407060603027) (lf 6241869909) (lf 127556637884486) (lf 120407060603027)) (node (lf 10994736874783114616866) (lf 16040927441) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 105015911309487) (lf 116559775957036) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 14026940557) (lf 14966972615) (lf 8191210137324945391642) (lf 14026940557)) (node (lf 6375612447) (lf 15772459235) (lf 8191327257303536304202) (lf 6375612447)) (node (lf 11879702695) (lf 893021) (lf 11879702695) (lf 11879702695)) (node (lf 15235342531) (lf 126457528238156) (lf 15235342531) (lf 15235342531)))) (node (node (node (lf 106663500726404) (lf 1035941177416278210) (lf 119860458373196) (lf 106663500726404)) (node (lf 954846693886673028) (lf 48384216547348) (lf 8191327237512327004198) (lf 954846693886673028)) (node (lf 88521290481808) (lf 9076870068535266164902) (lf 88521290481808) (lf 88521290481808)) (node (lf 30239992635415) (lf 3178833) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 42334217805837) (lf 58829979623499) (lf 1044939576281907208) (lf 42334217805837)) (node (lf 119307817394325) (lf 119311240331416) (lf 7969849220534656024624) (lf 119307817394325)) (node (lf 125355869642884) (lf 7315693613) (lf 125355869642884) (lf 125355869642884)) (node (lf 1515702) (lf 126454307012636) (lf 1515702) (lf 1515702))) (node (node (lf 1695903) (lf 14027432077) (lf 8781623033578455236620) (lf 1695903)) (node (lf 837756402579759250) (lf 6241820701) (lf 999917876880851032) (lf 837756402579759250)) (node (lf 26941055131661) (lf 1712305) (lf 26941055131661) (lf 26941055131661)) (node (lf 105015844126878) (lf 8486484153190006341676) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 1543675923) (lf 12396576851988690042896) (lf 828753601907441700) (lf 1543675923)) (node (lf 4228112407) (lf 15504007331) (lf 1044957173836922968) (lf 4228112407)) (node (lf 16040452263) (lf 901182) (lf 16040452263) (lf 16040452263)) (node (lf 15369609411) (lf 125358956118106) (lf 15369609411) (lf 15369609411)))) (node (node (node (lf 11074084997) (lf 44535120453641) (lf 119860995244116) (lf 11074084997)) (node (lf 100615582834835) (lf 6375923735) (lf 1071984265803972646) (lf 100615582834835)) (node (lf 12013838499) (lf 128108541542600) (lf 12013838499) (lf 12013838499)) (node (lf 101717107957911) (lf 3252619) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 112710479126669) (lf 129206375243971) (lf 8781623031379431981064) (lf 112710479126669)) (node (lf 7969822186296669536392) (lf 122610245066955) (lf 8191327243009885143088) (lf 7969822186296669536392)) (node (lf 126455515504802) (lf 7449927759) (lf 126455515504802) (lf 126455515504802)) (node (lf 104466155454618) (lf 112161729380396) (lf 104466155454618) (lf 104466155454618))) (node (node (lf 1140957193) (lf 7449747535) (lf 972878684514615316) (lf 1140957193)) (node (lf 88521223397525) (lf 14967062734) (lf 130857454469230) (lf 88521223397525)) (node (lf 97318390243469) (lf 2023635) (lf 97318390243469) (lf 97318390243469)) (node (lf 507936) (lf 1490998) (lf 507936) (lf 507936))) (node (node (lf 14161191059) (lf 941365585509941392) (lf 7969786163542802956324) (lf 14161191059)) (node (lf 12819112095) (lf 7248584802) (lf 12819112095) (lf 12819112095)) (node (lf 3288702993) (lf 3227913) (lf 3288702993) (lf 3288702993)) (node (lf 13758963845) (lf 102266795671606) (lf 13758963845) (lf 13758963845)))) (node (node (node (lf 11074183301) (lf 15638012103) (lf 828744803935240200) (lf 11074183301)) (node (lf 18143619768341) (lf 729173) (lf 15570763818) (lf 18143619768341)) (node (lf 1017911383462019235) (lf 130857656139978) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 135802102669463) (lf 109961363914776) (lf 135802102669463) (lf 135802102669463))) (node (node (lf 774704907479523460) (lf 1053955576194228418) (lf 7969732107153134878732) (lf 774704907479523460)) (node (lf 87421711769747) (lf 122060489244874) (lf 1071984266475061296) (lf 87421711769747)) (node (lf 2617548809) (lf 16040911055) (lf 2617548809) (lf 2617548809)) (node (lf 4228341815) (lf 128654404042796) (lf 4228341815) (lf 4228341815))) (node (node (lf 3288604689) (lf 16040730831) (lf 972878684648833046) (lf 3288604689)) (node (lf 87971467575436) (lf 6913040483) (lf 1044949476047454278) (lf 87971467575436)) (node (lf 96768634421388) (lf 1728691) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728707) (lf 116561655005256) (lf 1728707) (lf 1728707))) (node (node (lf 12013756563) (lf 745555) (lf 127555698196516) (lf 12013756563)) (node (lf 14966579355) (lf 15638241445) (lf 14966579355) (lf 14966579355)) (node (lf 1466419) (lf 3211535) (lf 1466419) (lf 1466419)) (node (lf 15369609349) (lf 112162668904506) (lf 15369609349) (lf 15369609349))))) (node (node (node (node (lf 1335443) (lf 1630279) (lf 116561655005256) (lf 1335443)) (node (lf 117108525670547) (lf 14698569875) (lf 972878685722574886) (lf 117108525670547)) (node (lf 88521357631641) (lf 9076870068535266394278) (lf 88521357631641) (lf 88521357631641)) (node (lf 12550824099) (lf 3309867) (lf 12550824099) (lf 12550824099))) (node (node (lf 109960827576452) (lf 14564270217) (lf 1044931879700398088) (lf 109960827576452)) (node (lf 101715631349911) (lf 5973286937) (lf 855785096081817648) (lf 101715631349911)) (node (lf 94569074278532) (lf 7315742797) (lf 94569074278532) (lf 94569074278532)) (node (lf 7010591510958326464662) (lf 8633850931400998748188) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 1433745) (lf 14027432139) (lf 972878683977744396) (lf 1433745)) (node (lf 120409073885339) (lf 6241869901) (lf 972888582535184458) (lf 120409073885339)) (node (lf 10994736881380318601250) (lf 1958065) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 105015911309471) (lf 8412670155297269645356) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 11879456905) (lf 16040714439) (lf 972878685319921696) (lf 11879456905)) (node (lf 2080595991) (lf 15369789635) (lf 1044953874362466378) (lf 2080595991)) (node (lf 12819243183) (lf 884828) (lf 12819243183) (lf 12819243183)) (node (lf 14161633475) (lf 1736788) (lf 14161633475) (lf 14161633475)))) (node (node (node (lf 872488965) (lf 126457260597442) (lf 125358016593996) (lf 872488965)) (node (lf 954848892909928580) (lf 50583441154068) (lf 1044953871946547238) (lf 954848892909928580)) (node (lf 1335331) (lf 9076870067985174806694) (lf 1335331) (lf 1335331)) (node (lf 34088551858214) (lf 3318163) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 9887652997286160605188) (lf 120410416455883) (lf 1044943974328483848) (lf 9887652997286160605188)) (node (lf 119309428007061) (lf 52233044189259) (lf 1044939578966261808) (lf 119309428007061)) (node (lf 6912663591) (lf 7315497005) (lf 6912663591) (lf 6912663591)) (node (lf 1515672) (lf 112160655638556) (lf 1515672) (lf 1515672))) (node (node (lf 1695919) (lf 114362968260748) (lf 828744804740546580) (lf 1695919)) (node (lf 981871590655615122) (lf 6241755165) (lf 127557845844056) (lf 981871590655615122)) (node (lf 24741897609229) (lf 130857454665904) (lf 24741897609229) (lf 24741897609229)) (node (lf 105015575691422) (lf 8634058105779951190060) (lf 105015575691422) (lf 105015575691422))) (node (node (lf 10134659219) (lf 14027448525) (lf 101166075953188) (lf 10134659219)) (node (lf 6375596055) (lf 15772442819) (lf 8781650096957661364312) (lf 6375596055)) (node (lf 16040583343) (lf 770110) (lf 16040583343) (lf 16040583343)) (node (lf 15369674947) (lf 1867876) (lf 15369674947) (lf 15369674947)))) (node (node (node (lf 1122437) (lf 48933166964745) (lf 8634103163766457532500) (lf 1122437)) (node (lf 86871620378770) (lf 48384015122454) (lf 101166881308714) (lf 86871620378770)) (node (lf 15235063971) (lf 1925227) (lf 15235063971) (lf 15235063971)) (node (lf 105015777091751) (lf 3187075) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 112711552868493) (lf 129207314784459) (lf 1044957168468213768) (lf 112711552868493)) (node (lf 7969822190145161576584) (lf 122610245066907) (lf 1044953872617635888) (lf 7969822190145161576584)) (node (lf 126456052375714) (lf 13503516619794991923246) (lf 126456052375714) (lf 126456052375714)) (node (lf 12752216218) (lf 1409068) (lf 12752216218) (lf 12752216218))) (node (node (lf 3288473613) (lf 14027448523) (lf 7010456384819777716246) (lf 3288473613)) (node (lf 88521223397517) (lf 14967062686) (lf 7969885257028256448574) (lf 88521223397517)) (node (lf 11812577444) (lf 2023603) (lf 11812577444) (lf 11812577444)) (node (lf 393248) (lf 112162668904506) (lf 393248) (lf 393248))) (node (node (lf 10403111059) (lf 1728595) (lf 855785095276511268) (lf 10403111059)) (node (lf 14966595743) (lf 59380406698020) (lf 14966595743) (lf 14966595743)) (node (lf 11879702701) (lf 3244301) (lf 11879702701) (lf 11879702701)) (node (lf 15369674953) (lf 8486340043499488362550) (lf 15369674953) (lf 15369674953)))) (node (node (node (lf 1220741) (lf 13490512009) (lf 828750301493461000) (lf 1220741)) (node (lf 13745439023113) (lf 729161) (lf 972881979022753834) (lf 13745439023113)) (node (lf 1351717) (lf 15973834978) (lf 1351717) (lf 1351717)) (node (lf 105015642841255) (lf 8633977029991542095896) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 918820095555379332) (lf 1053962173263995074) (lf 101164465340428) (lf 918820095555379332)) (node (lf 102815008792731) (lf 122060489244826) (lf 972881985465417790) (lf 102815008792731)) (node (lf 3288653833) (lf 16040911023) (lf 3288653833) (lf 3288653833)) (node (lf 516155) (lf 8043618180232095678508) (lf 516155) (lf 516155))) (node (node (lf 9731940489) (lf 13893198023) (lf 7969849206241004863510) (lf 9731940489)) (node (lf 86321998758028) (lf 7181475939) (lf 8191327255104513048646) (lf 86321998758028)) (node (lf 3288719403) (lf 135255098540210) (lf 3288719403) (lf 3288719403)) (node (lf 1859779) (lf 1638472) (lf 1859779) (lf 1859779))) (node (node (lf 14161240211) (lf 14698586323) (lf 7969849213937586257956) (lf 14161240211)) (node (lf 12819095703) (lf 127558718603428) (lf 12819095703) (lf 12819095703)) (node (lf 3959873587) (lf 3293455) (lf 3959873587) (lf 3959873587)) (node (lf 15369674885) (lf 8633995063081749282874) (lf 15369674885) (lf 15369674885))))))
set_option maxRecDepth 524288 in
private def p11214 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc3a1b2c007030e10740d98361039d0d460ed824b0482056c027804d08a2033a0f0c35b036500b61a880bb005a07e405d844f03c208ac0ed823d04ae098c2a5841106ca153a208c365059e14a4208402d817600b40fc8350805b00b405d844f075500b612f83510a3208ac016822b0a520fc42a181230a89146619383e286a30d441b2851907dd0e96192832907490bde02782f686a30d441dc8366805b00b41db43518a7a0d4220cc181038a06ca207c25704c60d3a1d8c36108390d4605d844f081e0ac61f182cf075502ee05d83e682fb0cb41b340bb87e60ec405d817d085e076c1208263047e09bc2a5822b05620d94162852908310ac611582b10796153420c42df8376024213dc3b70a9a0fc20bec17d01750926199836a82fb0ec4124855081770ec411583eb04f60fbc16f835102fa02ea2aac2c507d5103616282cb08190e4e030803c817702ec0dc40cf819e0e4a2a9c52907e10ac613d82d3056115460ed823e87270e4c0db42f78092095c0bd834e85bb0b7417b43b9864a0ca41dc445785fe07f422b437183760dc21d8c3e70aa20ec41f98329059a0d9a15dc1b905760d7a1d8c3b1076d154626483aa8a9f14a41d6454d865214a22a5c3110a860c241a78217070500b601683e28a530b84199831a876b0ca419383b4848b0cbc016c02d04890ec629484c90a960ebe1d783b1059e102a1d7c2cb059a0eba2a5c54b07e5151e2a383ae8a9714a42a4c3e30a8f0c9c1b3440f86ce0c9c192840e8a8b0b8c18882ff024a14ca2a1c2e306220bfa12fc28701960afa0f0c1e104be08f2294c4c90a520926124853d085e092c0ac815b069607cc15480150a83084c1ef4393819e0e4a295c32506cd14a6295853d009a14a229fc181038e06ca295c53d0a5606dc0dc81870302073c02781770482149c0ab452b8a7a033c0c481b3037614ac1f5453d846608bc24e80cb019214fc077853d0246055a124c249069a056229fc22f093a0fcc06483ef05be0c940778157023e0bda29ec0ef001a00e40ac453b807614de29b82810526076c29cc087001914de0ed8291001a030c06f44e38666138a29ac04d039d14ce0ed800c81db03ec0e640bb817603b2298c1c106d914be08380508a5b0b841a844e385a6082427143ed87da14ae169836e8a53076c1204527800a04aa292c34b05fd148e038808e82bf0ccc201414581e6042a02bc15f028900be02b802e8a430c9428c4377801e0dda0bac1c106dd004e0098174850703f4141451f83b608f226ec0c705811326063849d857e116e1ae81b8889f031c2274451800e0004095412d825a008a218c4c909aa0c6424e4297853a09e414b4219813e10a210bc36105c60c12109c2170862084c2194217842e0862227c27f057d10761af81a905da0032035c06b02190d4e00d803c861b0b7417a428b858a09ec1454217842e0854275421989ba08642704309861a0d4c184431d846e0c72050c1bf06dd027604e841c813f027c05080a3089d027e228809f08b5147609f813d08e5146e1ac835d023901ce03e807301b50096009805f00490e2e133820c87130124023834086ff092c19bc1db04750c061c68132805f057c017417580be009a0a2c301063204440ba814507120e2c19b417582ea0dfc19b451985be0bd2284c2ff0042142228bc2e5063d145601d81588a2704bc244443f82a210fa1c7c33106d90dfe1c7837e8a2305941bc450f803601021bcc1130269050e16f82f6805f0534017401d803a0232017c02f06f2050a07cc0f900ee0262286c1bb036502460c081b281170244000808a8a17006c125850983b60802283c27f052514161ac82ff0042077410044f5818e119611b82c288c308dc15e4459818e0afa22bc2e900190ace13f82bc81df05dc28240ed858a03b2057c0af01b503b613d82b281d30004093403f803600fa073c0e901ce1182074c0e908ae03bc23240e981da03a4078845888c303ac0748460856f0bac18e4283856e0a0a16ac01705a9024e178809283cb096c16c41e383ca078c1af4393839e06040dc416f820605ba16bc1a9040905be0b782d683bf0b941914055801e01540ef439180ca093402041df805e0de40a241a983be07741af41a782de073a071c1a706ae06a2036c0e300d9084e10c821287170e2c1c9438f871e0e421bdc02105a9019e0f084f4802b0054033409385de0032036c06d013a024a136c015004d010e021826d06f514160bc80508a07018c0bd40ab815606ba1bbc055005e008c1ba8376877705cc0eb4399837e074a1c3c25903b2082a1bcc387071e0de21cbc06302aa0e5a1cac16502650e0e0b2850286ff0dfc021438180be0e021b9c14500860dcc1c14375872a0dd21cbc01900790e06009803c86fb0ccc1dd437387320df2096c381072e0dca094c129000604b2281c113026514060ec820e8397002c0934069802e01a20e4c1cb009607221c6c11902360d7a1b8c17103a509b61b8838d04d913fe08181cd009e0b6227ec1090112036a14dc29b09f709e414544f98002002410044f7822a06e2217c25f03c20902109c213085d13d612f820a89e7098412042d784d2014203ac075051102b605682ac80cf019c01342d58452009a111c2d7009a0b52034c0690446009a116c2c7045a0ac2141c07f019d0a061408283001906c60bf81bd0361) (ReplayFast.packedGroup 6 0xe2400d820103ba07641c8819501aa0a3e25484790296126a0cac049008a06bc0ca805f01aa0b6404180d9057a039c05d805780ae0a3c20943bd835a113a125c50b0496143c02483b904ab0d0c18f405789de13a412a805682db05b408e4185830606121bec37d07790e4600d8390805f00bc2094141885212a40a08478881f120c25c81410869029605283b684bb06fc1e040b3812a02ca12dc483086a04f424840af88461042052c0af05fa055417d80a50a1601cc20783b880e701cc18f40c1844609fc060425189e2136c1b484ec830b061400640a5815e055417e8123006600ec00d80a505020304009825104ea0974027804d026a073412d843706d212bc216813f091510de24a84bd027e10e2128c0c1069e094415e801304b60b4e16983ea84b710dc25d813f092509460b68134814b02bc17e8155024600cc01d8505014a06bc15680eb81aa133a052c01b0402076427c80130552035406082bd04b609d412e804f009a094409a81cd01a203ac05280e708b5015e25a84a109ca137c02b848c88b712dc27884a309ce138402b848e84b70aa41a7821306620dac19b83fa8183088c16180c105b209a412d834e81d7118c24d84c70952130c24384cd09a203ac02b40af8076006c23980af0a16076c1dc823f04c209fc15f80c5001a0ba422d40af82ae12ac0f780af00360aac1a582ff05d2113226bc27f05860364283445b85fe0a4e1a58156815f006c22d803302ae05dc25581ef01120d341a582ff06b20ba40578292820f003405e84d704d502be10780af05a209ac05ec00d00a2041c05e80da815f083c00680af09af088c06282c2815f09ac2698051017a02ba255c157003600ec10082e70a4912161b5836f02bf06fc0af445f86de06fc0e083f904920fda0afc15f08090a5626b829508bd04ee24084b502761232239c45b0a2d108e0a0813b0845116e1a38156889f10ac255813f09111136140800d010e0a4a21dc03b049d10960df83d887f70b4c1fd4415897e12a40e8846688270b4c20a4411890a1474212440d809201340864377852602c40704109804e042401442a7821214ba080c2a901aa084c2198377089501ce172832304c60d0c17f81db0042048c19c833b026a0a9c11d834702b200cc0068051018a0a1c15f816f020203dc03980db06be0214208440985b20afa1d1c287057d0e7e0d7844e866f06fc1b642a7868e1452152c2e506460c7c131833685470a9c15182a5073d0a9e20482a70745102e0238045039d101e0e081d2876b12e42268151090500961da802507dd0f26286836e876b0fcc0a183b6864b031c0dc4143864a04840a143a7865a0c941e44189831206e2052c0a5014e036a1cdc16d06010d960108126855f0abc29441cb8042072c1004307832e06ca057c0b1015d08b602482d8804b009411680c7099206e41ae82c303b60a36130823c845b00941168219812e02ee20680ba834b036c06f8061008102fe001800b040102ee20582c70829025e1b3808d876a104c19783d2805f0a341d381d4801f11cc237843b0842003c017407582e6074a012c0250992031c1d982d9045e01a622d82c2804b088c11681f30552009403a8223045a02ec0f982a900d202fa03ac0bb03fa06040dc80c300ea0232012c1fd03da08b4012842f08a2025c0d98199060d00960128097845a07cc15481fd03da13f405f4025880e088c11680bb03e6035415481810a7e06e401280750349009611681ed03fa06040dc80c3051206cc0e2853f044602ec0f980e100ea11441b2824d004a025c107821304320e6a203c1f303da0c442714307800e0a2418341a7885e06ca06ac29d053e101a05fc22d03fa07cc0f6842f08a2001c1748289011a0d7c28c80f506c6115c05f811303660d940d3804f04160c22034c1fd03e607b427e8451035a061c06a81b900d203e405b451983fa07b41888363060e114227ec42f08a2001c174828906be0d8c2a181b901f206b428c41a581ae0434139824e80eb06040fe81ed09fa114403a83070a6a069229bc349049d06960c081ed03fa114418380d500d206cc0d280b680d306e406c8069049d035606a81b889fb06040fe81f303da114400382e905120d7c27e8535833206ca27ec2e9030213f417f81b3034a146605a805f04d913f61a4824f002602e405a80d7034a06da227c09701c508b6116827f089e031c1618261077108b60fc822c84fb022427e850f01bd08b61f583e307e609f4169822c882306bc071836281eb10440da80f501b5138e1a1820f04460fac1f883f309c60f7a228c42f001a030c0dc439d85420a7c1ce442f830e0624006405f8212038402f80b28823036c06f806102190fb616383c2877307e428f4307830e0ba41af42af86ce0abc124426786160c1c133820a8767040c0db43a78106041406d402d805a0fca1a8c3b3065a0e9a13dc36105da0d7a067c3e3058e0faa016c02d0aa202ec016842f04560d44003800b030e0904027804d04c609ec0d980cf037600ec0fc851502b60d2c089830907da0c942a9427b805a0d44005824104c601340278187000610bc115841104f50d4605d83b903f614ec05d802d07721144179835088a307e41f743b981760ee40fd824b0a6d10760278534877302ec01681f907720d9c164c3ab05920faa208c2ed06ca06cc1aa81cf0262)) (q (ReplayFast.packedGroup 6 0x7e40ef8013004601fc17282a504720c7c19d8347014a141c02f8089035d029614880e1054e0aaa04ac1ff03de10bc19282a480ff0b94152831f06620dac1b682d10992097203ac1bf00e901ee24b843f08dd017e24d84a9029a111a02dc389069d00be08181b48047008c02d8543017a07f40938113015202940f682e3006600ba02dc02300b600940678013055202b425b844b029a128a029c05f0932110c0a784748047016c012831100460b44242402380a6004c011853680bf017c0a581510881017e21e814d08e1008e0298023045e0c440ed822b01ae016c01280cf002607f417c82fd001a0edc02681850552017c03d8369076a05b41a0407b890211240a884b480bf07541b6836f020a0cc4053404d8392117c0d680b3038206fc1b483f900f60fda011c0530622016c01280cf00260134127834500fe0aa401181050775008e011807503760da402f407f80fe0efc051833680ff0a2c1e2404d8622016c01280cf0026076c120804f009a098c17e81cd0156034403882a901c2041403f81d503ae021404a814b078101fe056848300fe0da424040ad878206fc1be836c80a702b402d802504320c4406780130686121416882bd05520a1402981bb03aa04140534053841e0aa401280530909029e011836901d1014e0e58201002e007c07082d100a606bc053829506d2103a056c05b0622004c0ed80e70a3d02ae06e80df015a02ac02940e986da01d41be40e7809e009413181cb0402000c00b801f026a0384082848503aa0da4154825a80b7033c00982e501ce077c17f81db0a1202940548247046e0d3c198833907160db40dd81b306d60aa407480dd00b602ec10940e981a20114136821300b5039e172825481b708f41738508819f033c0128171084a074a017c3b1035a00ba058c2510162134c26a8369098103661a6824e81af03141d140af809e02ba067c2e5068e0c7a061c339063d02f60e585428177005c08440b3894e11140a88476815f01240bd40a9822a0d92052c00701d101ce172807281470f3c19983cc812b12941b484a0810b06fc0ea408183820fd203dc2e106520c6a02fc46909b2074425a4053897e13341b484d080570afc062800c804711ac25c81d106d9004e01581ef03f2004c01180250a1e011402480530476077a029c0c704fe1022011c013005607bc00d80230246012e21782810095008e0118013005607bc00d82ff06b20d6c174804b801a113404380c30102036c05480f4806b10a4254813f090d00ae009802b004a142c0ef402b8026006c01d8201004600ac021402f8552133a015c1ad030214d40d4402385fa0a4a009c0230622006c015802f0722004c0fc81ef0a1e0114024806100c6017c226834f000e0ce41dc84d701a209f40d7839d0829004e015802f0722008c17183110a86006c093800b040200d4025817b0025012e005804f067e082c2a540138036049c0058113002600ce1aa82668027006c0938113022a004c13d83bc805f008c2a1801b024600bc0f7844c805f008c188854302aa00cc01d8123005e0cf413a801b002608040ec85408057008c188854300360aa40fc829100560e4428780450092018c1a7833907720694093800701a20304159402b85520a440f781f90046150c00d803302460554015802e808306141af402f86220d3c13a804f04b20c2410b81328057150c019833d067e048c05e82aa804700bc05281490722006c02081f903de143c022804900c60d3c1988389062e0b940ef82ff06fe049c13f810f0046141c06c840880470db414881490a1e0124106806300a60e44009802b00f606fc0e1814702e60eec1c28427096612c422980a306ea08540088022808300bc05281490082018c0bd804b009e05a40b382a901aa0b641284043855203aa020c02f014a05241c8834f0036142c0ef8389008207b404280d50292006c0938113071201040f6838b04860cc4285839100260aa4109801306d60db4078804280b706fc1fd404389ce10cc275848f096e094c02d81630085021600982ff08ae0d641ad80d505520a3c0d781ad010a025405980d7010100be1a582f9014a0524125802e80f705cc03a8153037e0cbc1eb402f85fa02940a48013005e06b405781f90a1e011c09c807a815f00bc0d682fd014a0354154828e80f702bc210851d08d900be017801b014a05240fc850f008a01240f782d9056601ec14c844d000e0344041c27d073901ee017801b014a05240fc850f008a012416c82b3008e0bf403d8135000e03440a481a504fa0a440d7828e80f7006c0f780a5029207e4287818505f2011402482d905fa077c08e8281057a052404680cf06cd00be17c80a50292006c017807b030a020c0d1816b06be03b40e681350206001c1608288810702940ef82fd0552035403f80130686057c207407f895a11fc0a5849e80f7002c0f68135008e143a02bc07b06bd00be02b801b014a0be417e814900be01040f682a909fe03540dd828f0322066408e835f001a09dc143807f005e04ea02fc047008a073202bc01b014a0aa402b81ed01aa0bf417c8013051e06bc0c2811d001a021404a80b30356035c1aa808080af029415482fd03be05242878389003608040ee81d90092011427c8391032a06a406a82d9073e0a3c15e819d0176034402f80e70106015a0cac1490a1e) (ReplayFast.packedGroup 6 0x2ee05d82f300520f542988407066205c407c404380860f9a05dc0e300520edc196817d059208dc05d82f4812708dc19180bf06b2024a07cc0a70151038e07183e281ef08ac19140f383660dc40ab40e386560272037c2ed00dd035e1658366817314cc06b409d85620d9a037c1830139007e1148225017201bc00f40dd844a0aa2068c31f06420bbc11d40bb85b60c8a03dc1b300f6073a04bc1e501a102260b2830080fb10ac2658215098900260c08009030900a61ea83f3005203d406e829f03ee0f7a025c2cb078500a601480f901ee03d406281f3055206b426783110a02130c27d83dd04120fa2014c0f901ee03d41d7809700520aa40d684cf062203cc193804b01120ea2014c0f5062603e407b83af005206b4267807d01f6088410d80bb01c503ee0d6813706ce0c9c28983e480fb0c4c2a1847d026e089c03e40f981ea022c07c40f387c20f6c07983e481f303dc073854881ef03d40fc8052811303dc1d64053811203e402983e281f30ac42a34089811203d207bc2e1025e082418140f58a420fba079c27905c214b41048303031a0a5a078c1ed08ad0256167824480af03fc02b400380060252037c0b900de02da076c0c901da0b041ae802e81db032416140eb805a093a074c0cb0371034e06581888033006406940e787ce0b2c1f140e3869e0e0c18440e1874a0d4206fc3a7078e0ca420b40dd853a0f9a06dc3c5058a0f2a062c0c507cd035e05582bc80c7018c02d40d3807a0e5c02d405184e609bc02840d1808a028a067c1c5038e0142066c22305b203f41614031849e0af401880aa8153055c0548158811f023c12740c5859a0eaa061c131002503060e981710a29020e1728082810f07ec043409388ca032c230823701260c840b782730062093a05fc1e10645021e10184650196021a05ec03b02b502ee1988530816b00ec0ae40b3859a010a058c31d06b2118203ac35b06ae0d74185839b00e902be174811305fd0236150808c815b0d7c055c287050a0032054c01902550116024804505b1029e178831e814b00b41594015830a0052051c353049d019611b82b6801308cc004403386b200ca01fc065007d00ce142803280cf019c1c3824e813f0ae4279409d8262047204dc1590251024e04983228133078c1054095800e002c05f84570409023e00d82d6811b0a741d0408b83e6003a044c1f7001d021e00682f1010708dc19140238136022c011407984d20b6202bc1a1013201e402b408182060b62035c26100d5007e00f808e80ff11f403ec489027a10aa03dc1b901f606ca03bc1bf0101005e00b802680eb0d5c1ad830480a70c9c025400980120a141618053057901ce00680cb036d01c61f78121076d00fe126803e80db00b415e406b83ce0ad4120405f86be0c3c1c6816b033e04ca02cc23709b900be07e802e80ab0bac061405381fa0332026c3970239012e1678366804300842994043853a13ea008c05900da0044096404182fe06f40c7401d83c20c7a00ac19906bd004e1b0830a801f00540fc800f003a150c091801503fe07bc00980410a72037c07080f3021a05e40ac4041801e005400e81ff0a86048c0f782e300860d8414080408087005400780130112038406f801d0a86048c0ff81ef001a0314021833d067e0a9a021c0150446007400780130112038405d831103fe150c091804b01be03e405a829900860724058404b835e022414080528087003c00e8543024600540ff81ef00950076021800f002a004c0f7804d005207fc00e8281001a021c06f807700a601540bb815880ab03b409a80e280a70ddc0d74043802a003c0098159001e07bc0ff8013009a00a4006808701be01f406280e101e60a040bc8177069a0d1c0358363041e041c1af82e5047d00a6174812305fd00760078015002607bc0ff815b0246114200ac00f00260564007801d002a0d3401480670875007600a800f0a86049410081d906220b8c28284f9003a010a014c34d068e152a00ec1ad06c20ec40c9830a802b003c00980150052056c00e840d02b2048c092806b069a01cc07b843b0a6607b406b8240805300540d7800f0026056c00e840d02b2003c09280290292004c069851106960d1c03980db00a5007607080dd00e20072029c2ad00a610c415140538936131c2438447085213440b081110632015200ac00f002a004c0ac4015801e004c029815b01360bf40f6820f002a0524069834d0201014e04d800f0292004c0ad812500a6056400a834d01a608040ec810080a7004c007804d85fa056a015c3e705160faa007c04d0056017c007829900a6141a02fc0d5001d00ae015800f00260a9410c808303fe07bc14c844d000e034407980e100a702241ce402b8056013600781f901a900ae0078025012a0352011c09f083e027420d400f8046003c18882e303f2030c015804d04fe0acc16180fd018202bc16c404d804a0edc03a804d06ce100416383fc809b0cbc19483fe801f008c0fc800e80570ee413182f6801f008c02f800f00560acc1688025090900ae012802b00ea02342028401055e100a015c3c1037e0db405183ed012d003e02f8025004607fc0f7801301a608ac1dc823f051a01241318257015e09fc0158027069e043c17482fd015a01340298185052204741af80e10336041403d81d7010a052c007405f8046))) (q (q (ReplayFast.packedGroup 5 0x24c016801104be02e40c380930006001c1a48001004a0af412780a306aa0d641c9804901ba007c010840b00460474004c2fd0011008e18381a1016e023426140218016069a00fc21d013100460018001002a03b41a48025045a028a003c349000200941c082d5049e08dc022802c800700040038025008a000c01e8011002b08dc1178233013e020421781b4802303b407940078002009412f8093000e127406480030172002c0c38113023602bc10281a704e205ac0e7806f03460aec12780a30a06016a001c1f50036019c001400980f2038405980de800f0024000812900220d641ae800703ea0474055401188c201b2004c08303e600b415e800780661404001c0d505521382000c0010116000c003803b00d20a0c06640078002022c0038155007201a41a5800304ca013c01d828301da00dc008800905a20f22008c0cb01e2073c03d81ad034e0d5c03a81e90112009a003c00304d20004137804f011600e4076834f02ae0bf400381cf01c6069a003c001011600e4034803b00060a0c027826f04d20d3c0ab803706f6032c076810b001201c40d9837905fa04ac0718315022e00540f88225003e023401a4001845e000c15c8001076603ba000c00100060ae40ab84f7004100060018233045e001c000808100e5000e049802d04be137407682c1057a0acc1aa835906ba0a140458039006e069c0068145007e0d1c0bb80ef069a0d2c0aa804d04d601ec04d800300ae086c10f818b0422008c05b8523011a11742338455002210a201fc2bd050a022c01c81a7037600dc12f800d05660d741aa809302ae048c01f808f014202c41c7834e81630d0c10e826a8143033c014403f8116137401f408b81b2056203cc367009701e407380c501160fbc06280e70096052401283d9037e02841b682d1066202c403f404b81ce02d400b804b030203140dc80c700f1012e1ec804b018a06fc06040b5818a022c1f7404b818a036c0258025078206fc05a82d106da0cc405883d3011614841e840b5818a036c025802501420f0204dc16b032e0e5408c807b039101fe29083f280fb04440b0837280ef07cc0fb80e680b307b40fe8184804f0c54013807e8097012c1e2402580b20092038c1810761005e05d8071002e0d3428a4017817600a403882f300ee0d2c0bc843b046a08c40d6809b07be005c105807c813701c405d802905e601dc1a380a703ea04ac05e40778076026c05a407180ee02ec014805905e604a40d6822305a601c423d407785e607240d6812900e201dc23b405989ea0d6402c40798aaa0f9a02cc237063a0164076807881e7079412740e38016149a05fc11f01e5) (ReplayFast.packedGroup 4 0x141f98329000607e403c4003800a0edc004800300ee003a001c00307e500261db800507e60ca404e4005876e0b9400483ab001600141f1400b83e607e41ef804b05360f9a004c00f000f01dc0fb8042800b03dc04a400386520d9a000c00303f607ac000827f03f207c4043842f004a029400a802f012d000e00180050036024c008809301da093c02884190051000e0498009000e0034005820504e2000c17680150002009400c400380120034005820504e2001c00182070002009400980c3002a006612780630145004e00a8271030e000401280a3008e01ea006c0d30a6602e40768001004a025a004c0070006081c0f681fd085e002407480f0801307f40f6842f010606e417d80cb001a02bc0d3800904de09cc0504009802a000401280a300020094205801300320114075400780120d24003824f0036000401280a3003e0084018401f80020d2401280070146012407682d8801300041a48025000e028c02480ed05b200041a48025000e028c2058181049e01841c0834b012600c415e80dd0012146c18381a1016e02340a040078686000c10382370466001c00ac0150059001e0fe81f5062a00b404f806b03720d5c1ad805f036d000e00183430692001c00281fd03ea006c18a824f00ca0046016809f0372060401440078022)) (q (ReplayFast.packedGroup 3 0x14c001c029000a0fcc00083f1000607e407a400386c2000c02580d50a560fbc171854303fa016409180ad00550016003807f07dd0006001814900020f54014853102ea0c5c198833505a200141ec8085073206c402080e500ba01f2002c0290a2e007418f83ef083a0d6405d801708b20342000c009000a0fcc1998249064e0cdc1f183d900020b4a002c00506da074c198800c801300241f9800506da0cc400583d9073200360b88003014e145c054400b8006060428b83ef017e0b72004c333066e0db416f83d8800b06ec0488424800700141f883b700060fbc196830c800b000c1db83ef028601541f94003876e) (ReplayFast.packedGroup 0 0x41f8805507e6000c1f18327000a035c1f3400587e6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11214 : (runProg 5 (evenMask 217) (s11214,get4 s11214 0) p11214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h52 h64 h84 h85 h90 h98 h107 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u3 := (R (R (R (R Z4285 u26 26) u48 48) u90 90) u112 112)
  have u67 := (R (R (R (R Z4286 u26 26) u48 48) u90 90) u112 112)
  have u5 := (R (R (R (R Z4287 u26 26) u48 48) u90 90) u112 112)
  have u69 := (R (R (R (R Z4288 u26 26) u48 48) u90 90) u112 112)
  have u20 := (R (R (R (R (R Z5081 u26 26) u48 48) u84 84) u90 90) u112 112)
  have u32 := (R (R (R (R (R Z5345 u26 26) u48 48) u90 90) u96 96) u112 112)
  have u43 := (R (R (R (R (R Z5383 u26 26) u48 48) u90 90) u107 107) u112 112)
  have u60 := (R (R (R (R (R Z5401 u26 26) u48 48) u90 90) u112 112) u124 124)
  have u63 := (R (R (R (R (R Z5402 u26 26) u48 48) u90 90) u112 112) u127 127)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u59 := (R u63 (R u60 (R u57 Z3019 57) 60) 63)
  have u188 := (R (R u60 (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s11214 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u98 Z1760 98),(R (R Z5559 u48 48) u112 112),(R u65 Z21 65)⟩,⟨Z436,(R u121 Z2117 121),Z7561,Z436⟩,⟨(R u71 Z749 71),Z2632,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 Z1274 121),Z3422,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u98 Z1855 98),(R Z6796 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z551,(R u60 (R u43 Z2252 43) 60),(R Z7682 u85 85),Z551⟩,⟨(R u20 Z877 20),(R (R (R Z2769 u85 85) u118 118) u125 125),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1384,(R (R Z4861 u48 48) u112 112),Z1384,Z1384⟩⟩,⟨⟨(R Z296 u69 69),(R Z1923 u69 69),(R Z6978 u85 85),(R Z296 u69 69)⟩,⟨Z629,(R (R Z2345 u110 110) u125 125),(R (R Z7739 u28 28) u52 52),Z629⟩,⟨(R u20 Z982 20),(R Z2877 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z5228 u48 48) u112 112),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z2018 71),Z7262,(R u71 Z362 71)⟩,⟨(R (R Z704 u94 94) u110 110),(R u57 Z2518 57),(R Z7828 u52 52),(R (R Z704 u94 94) u110 110)⟩,⟨(R u7 Z1141 7),(R u121 Z3059 121),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u65 Z1698 65),(R (R Z5363 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u43 Z1773 43),Z5668,(R u65 Z32 65)⟩,⟨Z479,(R Z2131 u107 107),(R (R Z7595 u28 28) u52 52),Z479⟩,⟨Z795,Z2662,Z795,Z795⟩,⟨(R u121 Z1280 121),Z3525,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),(R u98 Z1860 98),(R Z6844 u28 28),(R (R Z191 u67 67) u84 84)⟩,⟨Z579,(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7693 u28 28),Z579⟩,⟨(R (R Z912 u84 84) u90 90),(R u62 Z2781 62),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1392,(R (R Z4940 u26 26) u90 90),Z1392,Z1392⟩⟩,⟨⟨(R u71 Z322 71),Z1954,Z7031,(R u71 Z322 71)⟩,⟨Z641,(R u62 Z2358 62),(R (R Z7757 u28 28) u52 52),Z641⟩,⟨Z1076,(R u128 (R u120 Z2921 120) 128),Z1076,Z1076⟩,⟨(R (R Z1601 u96 96) u127 127),Z5273,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z2023 71),Z7483,(R u71 Z367 71)⟩,⟨(R u7 Z719 7),(R u121 Z2542 121),Z7843,(R u7 Z719 7)⟩,⟨(R u71 Z1165 71),(R u63 Z3231 63),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u98 Z1739 98),(R (R Z5377 u26 26) u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1818,(R (R Z5733 u48 48) u112 112),(R u1 Z37 1)⟩,⟨(R Z492 u90 90),(R u98 Z2177 98),Z7629,(R Z492 u90 90)⟩,⟨(R u1 Z823 1),(R u120 Z2693 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1368,Z3824,Z1368,Z1368⟩⟩,⟨⟨Z286,Z1900,(R Z6876 u52 52),Z286⟩,⟨Z591,(R (R Z2316 u61 61) u173 173),(R Z7716 u52 52),Z591⟩,⟨Z958,Z2825,Z958,Z958⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5014 u48 48) u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1977,(R Z7072 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z651 u69 69),Z2401,(R Z7765 u28 28),(R Z651 u69 69)⟩,⟨Z1088,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z1088,Z1088⟩,⟨(R u32 Z1614 32),(R (R Z5292 u48 48) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩,⟨⟨(R u65 Z418 65),(R u120 Z2068 120),(R Z7508 u85 85),(R u65 Z418 65)⟩,⟨(R u7 Z725 7),(R u121 Z2551 121),(R Z7851 u52 52),(R u7 Z725 7)⟩,⟨Z1182,Z3318,Z1182,Z1182⟩,⟨(R u98 Z1749 98),(R (R (R (R Z5398 u26 26) u48 48) u90 90) u112 112),(R u98 Z1749 98),(R u98 Z1749 98)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1836,(R (R Z5818 u48 48) u112 112),(R u65 Z67 65)⟩,⟨(R (R Z545 u67 67) u107 107),Z2242,(R Z7639 u85 85),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z851 65),Z2735,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1374,Z3868,Z1374,Z1374⟩⟩,⟨⟨Z292,Z1911,(R Z6883 u52 52),Z292⟩,⟨Z598,Z2336,Z7729,Z598⟩,⟨(R (R Z968 u67 67) u84 84),(R u120 Z2852 120),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R Z5202 u26 26) u90 90),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z2010 71),Z7185,(R u7 Z339 7)⟩,⟨Z683,(R (R (R Z2452 u107 107) u112 112) u127 127),Z7791,Z683⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R u121 Z2961 121),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R (R Z5333 u26 26) u48 48) u90 90) u112 112),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z427 65),(R u57 (R u43 Z2086 43) 57),(R Z7527 u28 28),(R u65 Z427 65)⟩,⟨(R u71 Z742 71),(R u98 Z2589 98),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u120 Z1224 120),Z3378,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u98 Z1755 98),Z5427,(R u98 Z1755 98),(R u98 Z1755 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u98 Z1761 98),(R (R Z5567 u48 48) u112 112),(R u65 Z22 65)⟩,⟨Z440,(R u121 Z2119 121),Z7563,Z440⟩,⟨(R u71 Z751 71),(R (R (R Z2637 u52 52) u59 59) u179 179),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u121 Z1276 121),Z3519,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R Z163 u3 3),(R u98 Z1857 98),(R Z6808 u28 28),(R Z163 u3 3)⟩,⟨Z557,(R u60 Z2256 60),(R (R Z7683 u52 52) u85 85),Z557⟩,⟨Z897,(R (R (R Z2770 u85 85) u118 118) u125 125),Z897,Z897⟩,⟨Z1385,Z4864,Z1385,Z1385⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1924,Z6988,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z631,(R (R Z2346 u110 110) u125 125),(R Z7750 u28 28),Z631⟩,⟨(R Z1044 u5 5),(R u128 (R u120 Z2909 120) 128),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R (R Z5261 u48 48) u112 112),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z2019 71),(R Z7358 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z710 7),(R u121 Z2535 121),Z7831,(R u7 Z710 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z3069 u107 107) u124 124) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5366 u26 26) u48 48) u90 90) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1813 u67 67) u107 107),(R (R Z5710 u48 48) u112 112),(R u65 Z33 65)⟩,⟨(R Z489 u90 90),(R (R (R Z2157 u34 34) u58 58) u170 170),(R Z7603 u52 52),(R Z489 u90 90)⟩,⟨(R (R Z808 u96 96) u112 112),Z2663,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1341,Z3613,Z1341,Z1341⟩⟩,⟨⟨Z247,Z1871,(R (R Z6846 u28 28) u52 52),Z247⟩,⟨Z584,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R Z7695 u28 28) u52 52),Z584⟩,⟨(R (R Z914 u84 84) u90 90),(R u62 Z2789 62),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1393,(R (R (R (R Z4945 u26 26) u48 48) u90 90) u112 112),Z1393,Z1393⟩⟩,⟨⟨(R u71 Z330 71),(R u98 Z1957 98),(R Z7032 u52 52),(R u71 Z330 71)⟩,⟨Z644,(R u62 Z2365 62),(R (R Z7761 u28 28) u52 52),Z644⟩,⟨Z1077,(R u128 (R u120 Z2922 120) 128),Z1077,Z1077⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5285 u48 48) u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z2024,Z7485,(R u71 Z368 71)⟩,⟨(R u7 Z720 7),(R u121 Z2544 121),(R Z7844 u52 52),(R u7 Z720 7)⟩,⟨(R u71 Z1172 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 Z1743 98),(R (R (R (R Z5390 u26 26) u48 48) u90 90) u112 112),(R u98 Z1743 98),(R u98 Z1743 98)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1823,(R (R Z5734 u48 48) u112 112),(R u65 Z62 65)⟩,⟨(R Z514 u3 3),(R (R Z2185 u110 110) u122 122),(R Z7630 u52 52),(R Z514 u3 3)⟩,⟨(R u65 Z840 65),(R u120 Z2704 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1369,Z3825,Z1369,Z1369⟩⟩,⟨⟨Z287,Z1902,(R Z6879 u52 52),Z287⟩,⟨Z594,(R (R Z2320 u61 61) u173 173),(R Z7725 u52 52),Z594⟩,⟨(R (R Z964 u67 67) u84 84),(R u63 Z2836 63),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z5043,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩⟩,⟨⟨Z334,(R u7 Z1981 7),(R Z7126 u52 52),Z334⟩,⟨Z652,(R u63 (R u43 Z2413 43) 63),(R (R Z7766 u28 28) u52 52),Z652⟩,⟨(R (R Z1100 u30 30) u150 150),(R u121 Z2955 121),(R (R Z1100 u30 30) u150 150),(R (R Z1100 u30 30) u150 150)⟩,⟨(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z5294 u48 48) u112 112),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z421 65),(R u120 Z2072 120),(R Z7512 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z733 71),Z2560,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 (R u20 Z1193 20) 32),Z3351,(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨(R u98 Z1750 98),(R (R (R (R Z5399 u26 26) u48 48) u90 90) u112 112),(R u98 Z1750 98),(R u98 Z1750 98)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u98 Z1846 98),(R Z6738 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨Z546,(R u43 Z2244 43),(R (R Z7648 u28 28) u85 85),Z546⟩,⟨(R u65 Z853 65),(R (R Z2740 u61 61) u181 181),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1376,(R (R Z4787 u26 26) u90 90),Z1376,Z1376⟩⟩,⟨⟨Z293,(R Z1919 u69 69),(R Z6949 u28 28),Z293⟩,⟨Z599,Z2339,(R Z7730 u52 52),Z599⟩,⟨(R u20 Z971 20),(R u120 Z2855 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1553,(R (R Z5203 u26 26) u90 90),Z1553,Z1553⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z2012 71),(R Z7192 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z701 u94 94) u110 110),Z2507,(R Z7792 u52 52),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R u121 Z2962 121),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5352 u26 26) u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z428 65),(R u57 Z2089 57),(R Z7528 u28 28),(R u65 Z428 65)⟩,⟨(R u71 Z745 71),(R u98 Z2596 98),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z3382,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u98 Z1756 98),Z5524,(R u98 Z1756 98),(R u98 Z1756 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u98 Z1762 98),(R (R Z5568 u48 48) u112 112),(R u65 Z23 65)⟩,⟨Z467,(R u121 Z2126 121),(R Z7578 u28 28),Z467⟩,⟨Z758,Z2660,Z758,Z758⟩,⟨(R u121 Z1277 121),Z3521,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R Z189 u67 67),(R u98 Z1858 98),(R Z6829 u28 28),(R Z189 u67 67)⟩,⟨Z575,(R u60 Z2258 60),(R Z7684 u85 85),Z575⟩,⟨Z909,(R u62 Z2777 62),Z909,Z909⟩,⟨Z1386,Z4931,Z1386,Z1386⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1949 u34 34) u166 166),(R Z6992 u28 28),(R u71 Z320 71)⟩,⟨Z632,(R u62 Z2354 62),(R (R Z7752 u28 28) u52 52),Z632⟩,⟨(R Z1046 u5 5),(R u120 Z2910 120),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1590,(R (R Z5270 u48 48) u112 112),Z1590,Z1590⟩⟩,⟨⟨(R u71 Z364 71),(R u71 Z2021 71),Z7367,(R u71 Z364 71)⟩,⟨(R u7 Z714 7),(R u121 Z2538 121),Z7837,(R u7 Z714 7)⟩,⟨(R u71 Z1161 71),(R u62 Z3191 62),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u65 Z1701 65),(R (R Z5368 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z1814 u67 67),(R (R Z5725 u48 48) u112 112),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z490 u90 90),(R (R (R Z2160 u34 34) u58 58) u170 170),Z7627,(R Z490 u90 90)⟩,⟨(R (R Z809 u96 96) u112 112),Z2664,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1355,Z3689,Z1355,Z1355⟩⟩,⟨⟨Z267,Z1879,(R Z6854 u52 52),Z267⟩,⟨Z585,(R (R Z2294 u112 112) u124 124),Z7701,Z585⟩,⟨(R (R Z916 u84 84) u90 90),(R u62 Z2790 62),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z4947 u26 26) u90 90),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R u71 Z331 71),(R u98 Z1963 98),Z7033,(R u71 Z331 71)⟩,⟨(R Z646 u69 69),(R u62 Z2367 62),(R Z7763 u28 28),(R Z646 u69 69)⟩,⟨Z1079,(R u128 (R u120 Z2924 120) 128),Z1079,Z1079⟩,⟨(R (R Z1603 u96 96) u127 127),Z5287,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z2053 u56 56),(R Z7491 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z722 7),(R u121 Z2548 121),(R Z7849 u52 52),(R u7 Z722 7)⟩,⟨(R u71 Z1174 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 Z1744 98),(R (R Z5391 u26 26) u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1825,(R (R Z5761 u48 48) u112 112),(R u65 Z64 65)⟩,⟨Z522,(R u43 Z2207 43),(R Z7632 u52 52),Z522⟩,⟨(R u65 Z845 65),(R (R Z2716 u84 84) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1370,Z3854,Z1370,Z1370⟩⟩,⟨⟨Z288,Z1903,Z6880,Z288⟩,⟨Z596,Z2332,Z7727,Z596⟩,⟨(R (R Z966 u67 67) u84 84),(R u63 Z2842 63),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5197 u26 26) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1987 7),(R Z7133 u28 28),(R u7 Z335 7)⟩,⟨Z679,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z7768 u28 28) u52 52),Z679⟩,⟨Z1114,(R u121 Z2956 121),Z1114,Z1114⟩,⟨(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R (R Z5320 u26 26) u48 48) u90 90) u112 112),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z422 65),(R Z2078 u112 112),Z7518,(R u65 Z422 65)⟩,⟨(R u71 Z739 71),(R (R (R (R Z2581 u34 34) u52 52) u58 58) u178 178),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u20 Z1194 20),Z3353,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u98 Z1751 98),(R (R Z5424 u48 48) u112 112),(R u98 Z1751 98),(R u98 Z1751 98)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u98 Z1847 98),(R Z6754 u28 28),(R u65 Z69 65)⟩,⟨Z547,(R u60 (R u43 Z2245 43) 60),(R (R (R Z7650 u28 28) u52 52) u85 85),Z547⟩,⟨(R Z859 u85 85),(R (R Z2766 u118 118) u125 125),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1377,(R (R Z4842 u48 48) u112 112),Z1377,Z1377⟩⟩,⟨⟨(R Z294 u69 69),(R Z1920 u69 69),Z6955,(R Z294 u69 69)⟩,⟨Z626,(R (R Z2342 u110 110) u125 125),(R Z7732 u52 52),Z626⟩,⟨(R u20 Z973 20),(R u120 Z2857 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u32 Z1554 32),(R (R Z5204 u26 26) u90 90),(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z2013 71),(R Z7253 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z702 u94 94) u110 110),(R u57 Z2509 57),(R Z7825 u52 52),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u121 Z2963 121),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5353 u26 26) u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z430 65),(R u57 (R u43 Z2095 43) 57),(R (R Z7529 u28 28) u52 52),(R u65 Z430 65)⟩,⟨(R u71 Z746 71),(R u98 Z2602 98),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1235,Z3384,Z1235,Z1235⟩,⟨(R u98 Z1757 98),(R (R Z5535 u48 48) u112 112),(R u98 Z1757 98),(R u98 Z1757 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1765,(R (R Z5665 u48 48) u112 112),(R u65 Z31 65)⟩,⟨Z473,(R u121 Z2128 121),(R Z7593 u28 28),Z473⟩,⟨Z785,Z2661,Z785,Z785⟩,⟨(R u121 Z1279 121),Z3524,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u98 Z1859 98),(R Z6837 u52 52),(R (R Z190 u67 67) u84 84)⟩,⟨Z578,(R u60 Z2262 60),(R Z7688 u28 28),Z578⟩,⟨(R (R Z911 u84 84) u90 90),(R u62 Z2780 62),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1388,Z4933,Z1388,Z1388⟩⟩,⟨⟨(R u71 Z321 71),(R u98 Z1951 98),(R Z6997 u28 28),(R u71 Z321 71)⟩,⟨Z635,(R u62 Z2356 62),(R Z7755 u28 28),Z635⟩,⟨(R Z1049 u5 5),(R u128 (R u120 Z2913 120) 128),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1591,Z5271,Z1591,Z1591⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z2022 71),(R Z7449 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z716 7),(R u121 Z2541 121),(R Z7838 u52 52),(R u7 Z716 7)⟩,⟨(R u71 Z1163 71),(R (R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64) u190 190),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5375 u26 26) u48 48) u90 90) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1815 u67 67) u107 107),(R (R Z5732 u48 48) u112 112),(R u1 Z36 1)⟩,⟨(R Z491 u90 90),(R (R (R Z2162 u34 34) u58 58) u170 170),(R Z7628 u52 52),(R Z491 u90 90)⟩,⟨Z811,Z2665,Z811,Z811⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z3756,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z268 u5 5),Z1899,(R Z6867 u52 52),(R Z268 u5 5)⟩,⟨Z588,Z2297,(R Z7703 u52 52),Z588⟩,⟨(R u20 Z926 20),(R u62 Z2792 62),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z5005 u48 48) u112 112),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1974 u110 110) u118 118),(R Z7043 u28 28),(R u71 Z332 71)⟩,⟨(R Z647 u69 69),(R u62 Z2368 62),(R (R Z7764 u28 28) u52 52),(R Z647 u69 69)⟩,⟨Z1082,(R u120 (R Z2927 u118 118) 120),Z1082,Z1082⟩,⟨(R (R Z1604 u96 96) u127 127),Z5288,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R u120 Z2059 120),(R (R Z7502 u28 28) u85 85),(R u65 Z415 65)⟩,⟨(R u7 Z723 7),(R u121 Z2550 121),Z7850,(R u7 Z723 7)⟩,⟨(R u71 Z1175 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z1746 98),(R (R (R (R Z5397 u26 26) u48 48) u90 90) u112 112),(R u98 Z1746 98),(R u98 Z1746 98)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z1827,Z5775,(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z541 u67 67) u107 107),(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R Z7633 u28 28) u85 85),(R (R Z541 u67 67) u107 107)⟩,⟨(R u65 Z847 65),Z2719,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1372,Z3866,Z1372,Z1372⟩⟩,⟨⟨Z289,Z1905,(R Z6881 u52 52),Z289⟩,⟨Z597,Z2334,(R Z7728 u52 52),Z597⟩,⟨(R (R Z967 u67 67) u84 84),(R Z2848 u56 56),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R (R Z5201 u26 26) u48 48) u90 90) u112 112),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z2007 71),Z7179,(R u7 Z337 7)⟩,⟨Z680,(R (R (R Z2450 u107 107) u112 112) u127 127),Z7778,Z680⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R u121 Z2957 121),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z5329 u26 26) u90 90),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z424 65),Z2083,(R Z7522 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z740 71),(R (R (R Z2582 u52 52) u58 58) u178 178),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u120 Z1212 120),Z3375,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u98 Z1752 98),Z5426,(R u98 Z1752 98),(R u98 Z1752 98)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u98 Z1848 98),(R Z6783 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z548,(R u60 (R u43 Z2250 43) 60),(R Z7656 u85 85),Z548⟩,⟨Z864,(R (R (R Z2767 u85 85) u118 118) u125 125),Z864,Z864⟩,⟨Z1378,Z4845,Z1378,Z1378⟩⟩,⟨⟨(R Z295 u69 69),(R Z1922 u69 69),(R (R Z6972 u28 28) u85 85),(R Z295 u69 69)⟩,⟨Z628,(R (R Z2344 u110 110) u125 125),(R Z7737 u28 28),Z628⟩,⟨(R u20 Z976 20),(R u120 Z2858 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5227,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z2016 71),Z7261,(R u71 Z361 71)⟩,⟨(R (R Z703 u94 94) u110 110),(R u57 Z2512 57),Z7827,(R (R Z703 u94 94) u110 110)⟩,⟨(R u7 Z1132 7),(R (R (R u121 Z2964 121) u122 122) u125 125),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R (R Z5356 u26 26) u48 48) u90 90) u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z431 65),(R u121 Z2115 121),Z7535,(R u65 Z431 65)⟩,⟨(R u71 Z748 71),(R (R Z2608 u118 118) u122 122),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z1248 57),Z3388,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u98 Z1758 98),Z5538,(R u98 Z1758 98),(R u98 Z1758 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11214 ok11214)
